# -*- coding: utf-8 -*-
"""
Orbit Pay - tap-to-pay + mini-bank + item register for ESP32 NFC readers and the
4.0" ESP32-32E touchscreen payment terminal.

New in this version
  * Items no longer need NFC or a printed barcode. Every item has a number: just WRITE that
    number on a piece of paper (big, dark digits, neat is optional).
  * Register tab: press Camera once, it stays on, and every number you hold up is read
    (OCR in the browser) and the item is added to the cart. Real printed barcodes and QR
    codes also still work where the browser supports BarcodeDetector.
  * Items tab shows each item's number. You can pick the number yourself (1-999).
  * Cards (accounts) still use NFC exactly as before.
  * The number reader loads tesseract.js from a CDN, so the browser needs internet.

Deploy exactly like before (Render / PythonAnywhere). The database does not change.
This is a play-money system for a hobby project. NFC UIDs are not secret,
so do not use it to move real money.
"""
import csv
import hmac
import io
import json
import os
import re
import secrets
import sqlite3
import time
from contextlib import contextmanager
from decimal import Decimal, InvalidOperation
from functools import wraps

from flask import Flask, Response, g, jsonify, request, session
from werkzeug.security import check_password_hash, generate_password_hash

# =============================== CONFIG ====================================
ADMIN_PASSWORD = os.environ.get("ORBIT_ADMIN_PASSWORD", "orbit-admin")   # CHANGE ME
DEVICE_KEY = os.environ.get("ORBIT_DEVICE_KEY", "orbit-device-key")      # CHANGE ME (same in the .ino files)

ONLINE_SECS = 25        # a device counts as online if it was seen this recently
RESULT_SECS = 5         # how long the terminal shows Approved / Declined
MAX_PIN_TRIES = 3
PIN_LOCK_SECS = 300
ENROLL_SECS = 30        # how long "link a card / tag" waits for a scan
MAX_CENTS = 10_000_000  # $100,000 hard cap per amount
MAX_QTY = 99
MAX_NUM = 999           # handwritten item numbers go from 1 to this
DEFAULT_ADMIN_PW = "orbit-admin"
DEFAULT_DEVICE_KEY = "orbit-device-key"
# ===========================================================================

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(BASE_DIR, "orbit.db")
SECRET_PATH = os.path.join(BASE_DIR, ".orbit_secret")


def _load_secret():
    try:
        with open(SECRET_PATH, "r") as f:
            s = f.read().strip()
            if s:
                return s
    except OSError:
        pass
    s = secrets.token_hex(32)
    try:
        with open(SECRET_PATH, "w") as f:
            f.write(s)
    except OSError:
        pass
    return s


app = Flask(__name__)
app.secret_key = _load_secret()
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    PERMANENT_SESSION_LIFETIME=60 * 60 * 12,
)
try:
    app.json.sort_keys = False
except Exception:
    pass

# ================================ DATABASE =================================
SCHEMA = """
CREATE TABLE IF NOT EXISTS accounts(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  name TEXT NOT NULL,
  uid TEXT UNIQUE,
  pin_hash TEXT,
  balance INTEGER NOT NULL DEFAULT 0,
  status TEXT NOT NULL DEFAULT 'active',
  failed_pins INTEGER NOT NULL DEFAULT 0,
  locked_until INTEGER NOT NULL DEFAULT 0,
  created_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS transactions(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  ts INTEGER NOT NULL,
  account_id INTEGER NOT NULL,
  type TEXT NOT NULL,
  amount INTEGER NOT NULL,
  balance_after INTEGER NOT NULL,
  memo TEXT DEFAULT '',
  charge_id TEXT,
  refunded INTEGER NOT NULL DEFAULT 0
);
CREATE INDEX IF NOT EXISTS idx_tx_ts ON transactions(ts);
CREATE INDEX IF NOT EXISTS idx_tx_acc ON transactions(account_id);
CREATE TABLE IF NOT EXISTS charges(
  id TEXT PRIMARY KEY,
  amount INTEGER NOT NULL,
  memo TEXT DEFAULT '',
  status TEXT NOT NULL,
  created_at INTEGER NOT NULL,
  expires_at INTEGER NOT NULL,
  account_id INTEGER,
  reason TEXT,
  finished_at INTEGER,
  balance_after INTEGER
);
CREATE TABLE IF NOT EXISTS devices(
  id TEXT PRIMARY KEY, role TEXT, last_seen INTEGER, info TEXT
);
CREATE TABLE IF NOT EXISTS events(
  id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER, kind TEXT, text TEXT
);
CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS cues(
  id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, name TEXT NOT NULL,
  target TEXT NOT NULL, info TEXT DEFAULT ''
);
CREATE TABLE IF NOT EXISTS items(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  name TEXT NOT NULL,
  price INTEGER NOT NULL,
  code TEXT UNIQUE,
  status TEXT NOT NULL DEFAULT 'active',
  sold INTEGER NOT NULL DEFAULT 0,
  created_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS cart(
  item_id INTEGER PRIMARY KEY,
  qty INTEGER NOT NULL,
  added_at INTEGER NOT NULL
);
"""


def init_db():
    c = sqlite3.connect(DB_PATH, timeout=15)
    try:
        c.execute("PRAGMA journal_mode=WAL")
        c.executescript(SCHEMA)
        cols = [r[1] for r in c.execute("PRAGMA table_info(charges)")]
        if "items" not in cols:     # upgrade an older database
            c.execute("ALTER TABLE charges ADD COLUMN items INTEGER NOT NULL DEFAULT 0")
        c.commit()
    finally:
        c.close()


init_db()


def db():
    if "db" not in g:
        c = sqlite3.connect(DB_PATH, timeout=15, isolation_level=None)
        c.row_factory = sqlite3.Row
        g.db = c
    return g.db


@app.teardown_appcontext
def _close_db(_exc):
    c = g.pop("db", None)
    if c is not None:
        c.close()


@contextmanager
def tx():
    d = db()
    d.execute("BEGIN IMMEDIATE")
    try:
        yield d
        d.execute("COMMIT")
    except BaseException:
        d.execute("ROLLBACK")
        raise


def now():
    return int(time.time())


def get_kv(k, default=None):
    r = db().execute("SELECT v FROM kv WHERE k=?", (k,)).fetchone()
    return r["v"] if r and r["v"] not in (None, "") else default


def set_kv(k, v):
    db().execute(
        "INSERT INTO kv(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
        (k, v),
    )


def log_event(kind, text):
    d = db()
    d.execute("INSERT INTO events(ts,kind,text) VALUES(?,?,?)", (now(), kind, text))
    d.execute("DELETE FROM events WHERE id < (SELECT MAX(id) FROM events) - 300")


# ---- sound cues: the server decides what sound each device / the dashboard plays ----
ALL_TARGETS = "reader,terminal,web"


def cue(name, to=ALL_TARGETS, info=""):
    d = db()
    cur = d.execute("INSERT INTO cues(ts,name,target,info) VALUES(?,?,?,?)", (now(), name, to, info))
    d.execute("DELETE FROM cues WHERE id < ?", (cur.lastrowid - 200,))
    return cur.lastrowid


def cues_since(target, after):
    """(cues newer than `after` for this target, newest cue id). after < 0 = just sync, play nothing."""
    d = db()
    last = d.execute("SELECT COALESCE(MAX(id),0) m FROM cues").fetchone()["m"]
    if after < 0:
        return [], last
    rows = d.execute(
        "SELECT id,name,info FROM cues WHERE id>? AND id<=? AND ts>=? AND (','||target||',') LIKE ? ORDER BY id",
        (after, last, now() - 8, f"%,{target},%")).fetchall()
    return [{"id": r["id"], "name": r["name"], "info": r["info"]} for r in rows], last


def cue_after_arg(j=None):
    try:
        return int((j or {}).get("cue_after", request.args.get("cue_after", -1)))
    except (TypeError, ValueError):
        return -1


# ================================ HELPERS ==================================
class Bad(Exception):
    def __init__(self, msg, code=400):
        super().__init__(msg)
        self.msg, self.code = msg, code


@app.errorhandler(Bad)
def _bad(e):
    return jsonify(error=e.msg), e.code


def to_cents(v, allow_zero=False):
    try:
        c = int((Decimal(str(v).replace("$", "").replace(",", "").strip()) * 100).quantize(Decimal("1")))
    except (InvalidOperation, ValueError, TypeError):
        raise Bad("Enter a valid amount")
    if c < 0 or (c == 0 and not allow_zero):
        raise Bad("Amount must be greater than zero")
    if c > MAX_CENTS:
        raise Bad("Amount is too large")
    return c


def uid_norm(s):
    s = re.sub(r"[^0-9A-Fa-f]", "", str(s or "")).upper()
    return s if 8 <= len(s) <= 20 and len(s) % 2 == 0 else ""


def code_norm(s):
    """Barcode or NFC tag code: letters, digits and . _ - only, 3-40 chars."""
    s = re.sub(r"[^0-9A-Za-z._\-]", "", str(s or "")).upper()
    return s[:40] if len(s) >= 3 else ""


# ---- handwritten item numbers: item "12" is stored as the code NUM012 ----
def num_code(n):
    return f"NUM{n:03d}"


def num_of(code):
    m = re.fullmatch(r"NUM(\d{3})", code or "")
    return int(m.group(1)) if m else None


def parse_num(v):
    try:
        n = int(str(v).strip())
    except (TypeError, ValueError):
        raise Bad(f"Number must be a whole number from 1 to {MAX_NUM}")
    if n < 1 or n > MAX_NUM:
        raise Bad(f"Number must be from 1 to {MAX_NUM}")
    return n


def next_free_num():
    used = {num_of(r["code"]) for r in db().execute("SELECT code FROM items WHERE status='active'")}
    for n in range(1, MAX_NUM + 1):
        if n not in used:
            return n
    return None


def mask_uid(u):
    return "\u2022\u2022\u2022\u2022 " + u[-4:] if u else None


def money(c):
    return ("-" if c < 0 else "") + "${:,.2f}".format(abs(c) / 100)


def admin_required(f):
    @wraps(f)
    def w(*a, **k):
        if not session.get("admin"):
            return jsonify(error="unauthorized"), 401
        return f(*a, **k)
    return w


def device_required(f):
    @wraps(f)
    def w(*a, **k):
        key = request.headers.get("X-Device-Key") or request.args.get("key") or ""
        if not hmac.compare_digest(key.encode("utf-8"), DEVICE_KEY.encode("utf-8")):
            return jsonify(error="bad device key"), 401
        return f(*a, **k)
    return w


def touch_device(dev_id, role, info=None):
    d, t = db(), now()
    row = d.execute("SELECT last_seen FROM devices WHERE id=?", (dev_id,)).fetchone()
    info_s = json.dumps(info) if info else None
    if row and t - row["last_seen"] < 5 and not info_s:
        return
    if row:
        d.execute(
            "UPDATE devices SET last_seen=?, role=?, info=COALESCE(?,info) WHERE id=?",
            (t, role, info_s, dev_id),
        )
    else:
        d.execute("INSERT INTO devices(id,role,last_seen,info) VALUES(?,?,?,?)", (dev_id, role, t, info_s))


def get_settings():
    try:
        timeout = max(15, min(300, int(get_kv("timeout", 60))))
    except ValueError:
        timeout = 60
    return {"merchant": get_kv("merchant", "Orbit Pay"), "timeout": timeout}


def acc_json(r):
    return {
        "id": r["id"], "name": r["name"], "uid": r["uid"], "uid_masked": mask_uid(r["uid"]),
        "has_pin": bool(r["pin_hash"]), "balance": r["balance"], "status": r["status"],
        "locked": r["locked_until"] > now(), "grad": r["id"] % 6, "created_at": r["created_at"],
    }


def item_json(r):
    n = num_of(r["code"])
    if n:
        label = f"#{n}"
    else:
        label = ("\u2022\u2022\u2022\u2022 " + r["code"][-4:]) if r["code"] else None
    return {
        "id": r["id"], "name": r["name"], "price": r["price"], "code": r["code"],
        "num": n, "label": label,
        "sold": r["sold"], "grad": r["id"] % 6,
    }


def apply_balance(c, acc_id, delta, typ, memo="", charge_id=None):
    row = c.execute("SELECT balance FROM accounts WHERE id=?", (acc_id,)).fetchone()
    nb = row["balance"] + delta
    c.execute("UPDATE accounts SET balance=? WHERE id=?", (nb, acc_id))
    cur = c.execute(
        "INSERT INTO transactions(ts,account_id,type,amount,balance_after,memo,charge_id) VALUES(?,?,?,?,?,?,?)",
        (now(), acc_id, typ, delta, nb, memo, charge_id),
    )
    return cur.lastrowid, nb


# ---- flash messages (short banners on the terminal) ----
def set_flash(kind, msg, secs=3):
    set_kv("flash", json.dumps({"id": int(time.time() * 1000) % 2147483000, "kind": kind, "msg": msg, "until": time.time() + secs}))


def get_flash():
    try:
        f = json.loads(get_kv("flash", "null"))
    except ValueError:
        return None
    if f and f["until"] > time.time():
        return {"id": f["id"], "kind": f["kind"], "msg": f["msg"]}
    return None


# ---- enrollment ("link a card" / "link an item tag") ----
def start_enroll(account_id):
    set_kv("item_enroll", "")
    set_kv("enroll", json.dumps({"account_id": account_id, "until": now() + ENROLL_SECS}))


def get_enroll():
    try:
        e = json.loads(get_kv("enroll", "null"))
    except ValueError:
        return None
    if e and e["until"] > now():
        return e
    return None


def start_item_enroll(item_id):
    set_kv("enroll", "")
    set_kv("item_enroll", json.dumps({"item_id": item_id, "until": now() + ENROLL_SECS}))


def get_item_enroll():
    try:
        e = json.loads(get_kv("item_enroll", "null"))
    except ValueError:
        return None
    if e and e["until"] > now():
        return e
    return None


# ---- cart ----
def cart_lines():
    rows = db().execute(
        "SELECT c.item_id, c.qty, i.name, i.price FROM cart c JOIN items i ON i.id=c.item_id "
        "WHERE i.status='active' ORDER BY c.added_at, c.item_id").fetchall()
    return [{"item_id": r["item_id"], "name": r["name"], "price": r["price"], "qty": r["qty"],
             "total": r["price"] * r["qty"]} for r in rows]


def cart_json():
    lines = cart_lines()
    return {"lines": lines, "count": sum(l["qty"] for l in lines), "total": sum(l["total"] for l in lines)}


def cart_change(item_id, delta):
    with tx() as c:
        r = c.execute("SELECT qty FROM cart WHERE item_id=?", (item_id,)).fetchone()
        q = min(MAX_QTY, (r["qty"] if r else 0) + delta)
        if q <= 0:
            c.execute("DELETE FROM cart WHERE item_id=?", (item_id,))
            q = 0
        elif r:
            c.execute("UPDATE cart SET qty=? WHERE item_id=?", (q, item_id))
        else:
            c.execute("INSERT INTO cart(item_id,qty,added_at) VALUES(?,?,?)", (item_id, q, now()))
    return q


def need_idle():
    if active_charge():
        raise Bad("Finish or cancel the current charge first", 409)


def cart_summary(lines):
    s = ", ".join((f"{l['name']} x{l['qty']}" if l["qty"] > 1 else l["name"]) for l in lines)
    n = sum(l["qty"] for l in lines)
    return s if len(s) <= 40 else f"{n} items"


def cart_checkout():
    need_idle()
    cj = cart_json()
    if not cj["lines"]:
        raise Bad("The cart is empty")
    if cj["total"] <= 0 or cj["total"] > MAX_CENTS:
        raise Bad("Cart total is out of range")
    t, cid = now(), secrets.token_hex(4)
    memo = cart_summary(cj["lines"])
    with tx() as c:
        c.execute("INSERT INTO charges(id,amount,memo,status,created_at,expires_at,items) VALUES(?,?,?,?,?,?,1)",
                  (cid, cj["total"], memo, "pending", t, t + get_settings()["timeout"]))
    set_kv("flash", "")
    log_event("charge", f"Cart {money(cj['total'])} sent to terminal - {memo}")
    cue("charge_new")
    return cid


def cart_clear():
    need_idle()
    d = db()
    had = d.execute("SELECT COUNT(*) n FROM cart").fetchone()["n"]
    d.execute("DELETE FROM cart")
    if had:
        log_event("item", "Cart cleared")
        cue("cart_cleared", "reader,web")


# ---- items: scanning (NFC tags on old items still work, but are no longer needed) ----
def item_by_code(code):
    return db().execute("SELECT * FROM items WHERE code=? AND status='active'", (code,)).fetchone()


def scan_item(item):
    if active_charge():
        cue("busy", "reader,web")
        return {"result": "busy", "name": item["name"]}
    cart_change(item["id"], 1)
    cj = cart_json()
    log_event("item", f"Scanned {item['name']} {money(item['price'])}")
    cue("item_added", info=str(cj["count"]))
    return {"result": "item", "name": item["name"], "price": item["price"],
            "count": cj["count"], "total": cj["total"]}


def item_flow(code):
    """Handles linking a tag/barcode to an item and scanning items.
    Returns reply fields, or None when the code has nothing to do with items."""
    d = db()
    en = get_item_enroll()
    item = item_by_code(code)
    if en:
        target = d.execute("SELECT * FROM items WHERE id=? AND status='active'", (en["item_id"],)).fetchone()
        if not target:
            set_kv("item_enroll", "")
        else:
            if item and item["id"] != target["id"]:
                log_event("tap_unknown", f"Code already used by {item['name']}")
                cue("duplicate")
                return {"result": "duplicate", "name": item["name"]}
            if not item and d.execute("SELECT 1 FROM accounts WHERE uid=? AND status!='closed'", (code,)).fetchone():
                log_event("tap_unknown", "That card is linked to an account")
                cue("duplicate")
                return {"result": "duplicate", "name": "a card"}
            d.execute("UPDATE items SET code=? WHERE id=?", (code, target["id"]))
            set_kv("item_enroll", "")
            log_event("enroll", f"Tag {mask_uid(code)} linked to {target['name']}")
            cue("item_linked")
            return {"result": "item_linked", "name": target["name"]}
    if item:
        return scan_item(item)
    return None


# ---- charges ----
def expire_charges():
    t = now()
    cur = db().execute(
        "UPDATE charges SET status='expired', reason='Timed out', finished_at=? "
        "WHERE status IN ('pending','need_pin') AND expires_at<?", (t, t))
    if cur.rowcount > 0:
        cue("expired")


def active_charge():
    expire_charges()
    return db().execute(
        "SELECT * FROM charges WHERE status IN ('pending','need_pin') ORDER BY created_at DESC LIMIT 1"
    ).fetchone()


def finish_charge(c, cid, status, reason=None, account_id=None, balance_after=None):
    c.execute(
        "UPDATE charges SET status=?, reason=?, account_id=COALESCE(?,account_id), finished_at=?, balance_after=? WHERE id=?",
        (status, reason, account_id, now(), balance_after, cid))


def settle(cid, acc_id):
    """Take the money. Returns (status, reason, balance_after)."""
    with tx() as c:
        ch = c.execute("SELECT * FROM charges WHERE id=?", (cid,)).fetchone()
        if not ch or ch["status"] not in ("pending", "need_pin"):
            return ("gone", None, None)
        acc = c.execute("SELECT * FROM accounts WHERE id=?", (acc_id,)).fetchone()
        if not acc or acc["status"] != "active":
            res = ("declined", "Card is frozen", None)
        elif acc["balance"] < ch["amount"]:
            res = ("declined", "Insufficient funds", acc["balance"])
        else:
            _, nb = apply_balance(c, acc_id, -ch["amount"], "payment", ch["memo"] or "Card payment", cid)
            res = ("approved", None, nb)
            if ch["items"]:                      # a cart sale: count the items and empty the cart
                for r in c.execute("SELECT item_id, qty FROM cart").fetchall():
                    c.execute("UPDATE items SET sold=sold+? WHERE id=?", (r["qty"], r["item_id"]))
                c.execute("DELETE FROM cart")
        finish_charge(c, cid, res[0], res[1], acc_id, res[2])
    name = acc["name"] if acc else "Unknown"
    if res[0] == "approved":
        log_event("payment", f"{name} paid {money(ch['amount'])}")
        cue("approved", info=money(ch["amount"]))
    else:
        log_event("declined", f"{name} declined ({res[1]}) {money(ch['amount'])}")
        why = (res[1] or "").lower()
        cue("declined_funds" if "insufficient" in why else "declined_frozen" if "frozen" in why else "declined")
    return res


def terminal_view():
    d, t = db(), now()
    s = get_settings()
    v = {"merchant": s["merchant"], "mode": "idle", "pin_len": 4}
    fl = get_flash()
    if fl:
        v["flash"] = fl
    ch = active_charge()
    if ch:
        v.update(
            mode="pin" if ch["status"] == "need_pin" else "charge",
            charge_id=ch["id"], amount=ch["amount"], memo=ch["memo"] or "",
            expires_in=max(0, ch["expires_at"] - t), total=max(1, ch["expires_at"] - ch["created_at"]),
        )
        if ch["status"] == "need_pin":
            a = d.execute("SELECT name, failed_pins FROM accounts WHERE id=?", (ch["account_id"],)).fetchone()
            v["holder"] = a["name"] if a else ""
            v["attempts_left"] = MAX_PIN_TRIES - (a["failed_pins"] if a else 0)
        return v
    fin = d.execute(
        "SELECT c.*, a.name AS aname FROM charges c LEFT JOIN accounts a ON a.id=c.account_id "
        "WHERE c.status IN ('approved','declined','cancelled','expired') AND c.finished_at>=? "
        "ORDER BY c.finished_at DESC LIMIT 1", (t - RESULT_SECS,)).fetchone()
    if fin:
        ok = fin["status"] == "approved"
        title = {"approved": "Approved", "declined": "Declined", "cancelled": "Cancelled", "expired": "Timed out"}[fin["status"]]
        sub = fin["reason"] or ("Thank you" if ok else "Payment not completed")
        v.update(mode="result", result={
            "id": fin["id"], "ok": ok, "title": title, "sub": sub, "amount": fin["amount"],
            "holder": fin["aname"] or "", "balance": fin["balance_after"] if ok else None,
        })
        return v
    cj = cart_json()
    if cj["lines"]:
        v.update(mode="cart", count=cj["count"], cart_total=cj["total"],
                 lines=[{"n": l["name"], "q": l["qty"], "p": l["total"]} for l in cj["lines"][:5]],
                 more=max(0, len(cj["lines"]) - 5))
    return v


# ================================== AUTH ===================================
_attempts = {}


@app.get("/api/session")
def api_session():
    return jsonify(authed=bool(session.get("admin")))


@app.post("/api/login")
def api_login():
    ip = request.headers.get("X-Real-IP") or request.remote_addr or "?"
    rec = _attempts.get(ip, [0, time.time()])
    if time.time() - rec[1] > 600:
        rec = [0, time.time()]
    if rec[0] >= 8:
        return jsonify(error="Too many attempts. Try again in a few minutes."), 429
    pw = str((request.get_json(silent=True) or {}).get("password", ""))
    if hmac.compare_digest(pw.encode("utf-8"), ADMIN_PASSWORD.encode("utf-8")):
        session.clear()
        session["admin"] = True
        session.permanent = True
        _attempts.pop(ip, None)
        return jsonify(ok=True)
    rec[0] += 1
    _attempts[ip] = rec
    return jsonify(error="Wrong password"), 401


@app.post("/api/logout")
def api_logout():
    session.clear()
    return jsonify(ok=True)


@app.get("/healthz")
def healthz():
    return jsonify(ok=True, time=now())


@app.after_request
def _headers(resp):
    if request.path.startswith("/api/"):
        resp.headers["Cache-Control"] = "no-store"
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    return resp


# ============================ ADMIN: DASHBOARD =============================
def tx_json(r):
    return {
        "id": r["id"], "ts": r["ts"], "type": r["type"], "amount": r["amount"],
        "balance_after": r["balance_after"], "memo": r["memo"] or "",
        "account_id": r["account_id"], "account_name": r["account_name"] or "Closed account",
        "refunded": bool(r["refunded"]),
    }


TX_SELECT = ("SELECT t.*, a.name AS account_name FROM transactions t "
             "LEFT JOIN accounts a ON a.id=t.account_id")


@app.get("/api/state")
@admin_required
def api_state():
    d, t = db(), now()
    tz = int(request.args.get("tz", 0) or 0)  # JS getTimezoneOffset(): minutes, UTC minus local
    local = t - tz * 60
    day0 = local - local % 86400 + tz * 60
    days = []
    for i in range(7):
        a, b = day0 - (6 - i) * 86400, day0 - (6 - i) * 86400 + 86400
        r = d.execute("SELECT COALESCE(SUM(-amount),0) s, COUNT(*) n FROM transactions "
                      "WHERE type='payment' AND ts>=? AND ts<?", (a, b)).fetchone()
        days.append({"start": a, "cents": r["s"], "count": r["n"]})
    accounts = [acc_json(r) for r in d.execute(
        "SELECT * FROM accounts WHERE status!='closed' ORDER BY id DESC")]
    stats = {
        "total_balance": sum(a["balance"] for a in accounts),
        "volume_today": days[-1]["cents"], "payments_today": days[-1]["count"],
        "accounts": len(accounts), "frozen": sum(1 for a in accounts if a["status"] == "frozen"),
        "volume_7d": days,
    }
    devices = []
    for r in d.execute("SELECT * FROM devices ORDER BY role, id"):
        try:
            info = json.loads(r["info"]) if r["info"] else {}
        except ValueError:
            info = {}
        devices.append({"id": r["id"], "role": r["role"], "last_seen": r["last_seen"],
                        "online": t - r["last_seen"] <= ONLINE_SECS, "info": info})
    expire_charges()
    ch = d.execute("SELECT c.*, a.name AS aname FROM charges c LEFT JOIN accounts a ON a.id=c.account_id "
                   "ORDER BY c.created_at DESC LIMIT 1").fetchone()
    charge = None
    if ch:
        charge = {"id": ch["id"], "amount": ch["amount"], "memo": ch["memo"] or "", "status": ch["status"],
                  "reason": ch["reason"], "holder": ch["aname"], "balance_after": ch["balance_after"],
                  "created_at": ch["created_at"], "finished_at": ch["finished_at"],
                  "expires_in": max(0, ch["expires_at"] - t) if ch["status"] in ("pending", "need_pin") else 0}
    en = get_enroll()
    ien = get_item_enroll()
    try:
        lt = json.loads(get_kv("last_tap", "null"))
    except ValueError:
        lt = None
    if lt:
        a = d.execute("SELECT name FROM accounts WHERE uid=?", (lt["uid"],)).fetchone()
        it = d.execute("SELECT name FROM items WHERE code=? AND status='active'", (lt["uid"],)).fetchone()
        lt = {"uid_masked": mask_uid(lt["uid"]), "ts": lt["ts"],
              "name": a["name"] if a else (it["name"] if it else None)}
    recent = [tx_json(r) for r in d.execute(TX_SELECT + " ORDER BY t.id DESC LIMIT 8")]
    last_id = d.execute("SELECT COALESCE(MAX(id),0) m FROM transactions").fetchone()["m"]
    events = [dict(r) for r in d.execute("SELECT ts,kind,text FROM events ORDER BY id DESC LIMIT 14")]
    items = [item_json(r) for r in d.execute("SELECT * FROM items WHERE status='active' ORDER BY name COLLATE NOCASE")]
    try:
        web_after = int(request.args.get("cue", -1))
    except ValueError:
        web_after = -1
    web_cues, cue_last = cues_since("web", web_after)
    return jsonify(
        cues=web_cues, cue_last=cue_last,
        server_time=t, stats=stats, devices=devices, terminal=terminal_view(), charge=charge,
        enroll={"account_id": en["account_id"], "expires_in": en["until"] - t} if en else None,
        item_enroll={"item_id": ien["item_id"], "expires_in": ien["until"] - t} if ien else None,
        items=items, cart=cart_json(),
        last_tap=lt, recent=recent, last_txn_id=last_id, events=events, accounts=accounts,
        settings=get_settings(),
    )


# ============================ ADMIN: ACCOUNTS ==============================
def need_account(aid):
    r = db().execute("SELECT * FROM accounts WHERE id=? AND status!='closed'", (aid,)).fetchone()
    if not r:
        raise Bad("Account not found", 404)
    return r


@app.get("/api/accounts")
@admin_required
def accounts_list():
    return jsonify([acc_json(r) for r in db().execute(
        "SELECT * FROM accounts WHERE status!='closed' ORDER BY id DESC")])


@app.post("/api/accounts")
@admin_required
def accounts_create():
    j = request.get_json(silent=True) or {}
    name = str(j.get("name") or "").strip()[:40]
    if not name:
        raise Bad("Name is required")
    bal = to_cents(j["balance"], allow_zero=True) if j.get("balance") not in (None, "") else 0
    pin = str(j.get("pin") or "")
    if pin and not re.fullmatch(r"\d{4}", pin):
        raise Bad("PIN must be exactly 4 digits")
    with tx() as c:
        cur = c.execute("INSERT INTO accounts(name,pin_hash,balance,created_at) VALUES(?,?,0,?)",
                        (name, generate_password_hash(pin, method="pbkdf2:sha256:150000") if pin else None, now()))
        aid = cur.lastrowid
        if bal > 0:
            apply_balance(c, aid, bal, "topup", "Opening balance")
    if j.get("enroll"):
        start_enroll(aid)
    log_event("account", f"Account created: {name}")
    cue("account_created", "web")
    return jsonify(id=aid)


@app.patch("/api/accounts/<int:aid>")
@admin_required
def accounts_patch(aid):
    a = need_account(aid)
    j = request.get_json(silent=True) or {}
    d = db()
    if "name" in j:
        n = str(j["name"]).strip()[:40]
        if not n:
            raise Bad("Name is required")
        d.execute("UPDATE accounts SET name=? WHERE id=?", (n, aid))
    if "status" in j:
        if j["status"] not in ("active", "frozen"):
            raise Bad("Bad status")
        d.execute("UPDATE accounts SET status=?, failed_pins=0, locked_until=0 WHERE id=?", (j["status"], aid))
        log_event("account", f"{a['name']} {'frozen' if j['status'] == 'frozen' else 'unfrozen'}")
        cue("freeze" if j["status"] == "frozen" else "unfreeze", "web")
    if "pin" in j:
        pin = str(j["pin"] or "")
        if pin and not re.fullmatch(r"\d{4}", pin):
            raise Bad("PIN must be exactly 4 digits")
        d.execute("UPDATE accounts SET pin_hash=?, failed_pins=0, locked_until=0 WHERE id=?",
                  (generate_password_hash(pin, method="pbkdf2:sha256:150000") if pin else None, aid))
        log_event("account", f"PIN {'set' if pin else 'removed'} for {a['name']}")
    return jsonify(ok=True)


@app.post("/api/accounts/<int:aid>/adjust")
@admin_required
def accounts_adjust(aid):
    a = need_account(aid)
    j = request.get_json(silent=True) or {}
    amt = to_cents(j.get("amount"))
    memo = str(j.get("memo") or "")[:60]
    kind = j.get("kind")
    with tx() as c:
        cur = c.execute("SELECT balance FROM accounts WHERE id=?", (aid,)).fetchone()["balance"]
        if kind == "topup":
            apply_balance(c, aid, amt, "topup", memo or "Top-up")
        elif kind == "withdraw":
            if cur < amt:
                raise Bad("Not enough balance")
            apply_balance(c, aid, -amt, "withdrawal", memo or "Cash withdrawal")
        else:
            raise Bad("Bad request")
    log_event("adjust", f"{a['name']}: {'+' if kind == 'topup' else '-'}{money(amt)}")
    cue("topup" if kind == "topup" else "withdraw", "web")
    return jsonify(ok=True)


@app.post("/api/accounts/<int:aid>/unlink")
@admin_required
def accounts_unlink(aid):
    a = need_account(aid)
    db().execute("UPDATE accounts SET uid=NULL WHERE id=?", (aid,))
    log_event("account", f"Card unlinked from {a['name']}")
    return jsonify(ok=True)


@app.delete("/api/accounts/<int:aid>")
@admin_required
def accounts_delete(aid):
    a = need_account(aid)
    db().execute("UPDATE accounts SET status='closed', uid=NULL, pin_hash=NULL WHERE id=?", (aid,))
    log_event("account", f"Account closed: {a['name']}")
    return jsonify(ok=True)


@app.post("/api/enroll")
@admin_required
def enroll_start():
    j = request.get_json(silent=True) or {}
    need_account(int(j.get("account_id", 0)))
    start_enroll(int(j["account_id"]))
    return jsonify(ok=True, seconds=ENROLL_SECS)


@app.delete("/api/enroll")
@admin_required
def enroll_cancel():
    set_kv("enroll", "")
    return jsonify(ok=True)


# ============================== ADMIN: ITEMS ===============================
def need_item(iid):
    r = db().execute("SELECT * FROM items WHERE id=? AND status='active'", (iid,)).fetchone()
    if not r:
        raise Bad("Item not found", 404)
    return r


def check_code_free(code, item_id=None):
    d = db()
    o = d.execute("SELECT name FROM items WHERE code=? AND status='active' AND id IS NOT ?", (code, item_id)).fetchone()
    if o:
        raise Bad(f"That code is already used by {o['name']}")
    if d.execute("SELECT 1 FROM accounts WHERE uid=? AND status!='closed'", (code,)).fetchone():
        raise Bad("That code belongs to an account card")


def code_from_fields(j, item_id=None):
    """Work out the item's code from the 'num' and 'code' fields. The number wins. Returns None for no code."""
    num_raw = str(j.get("num") or "").strip()
    raw = str(j.get("code") or "").strip()
    if num_raw:
        code = num_code(parse_num(num_raw))
    elif raw:
        code = code_norm(raw)
        if not code:
            raise Bad("Code must have at least 3 letters or numbers")
    else:
        return None
    check_code_free(code, item_id)
    return code


@app.get("/api/items")
@admin_required
def items_list():
    return jsonify([item_json(r) for r in db().execute(
        "SELECT * FROM items WHERE status='active' ORDER BY name COLLATE NOCASE")])


@app.post("/api/items")
@admin_required
def items_create():
    j = request.get_json(silent=True) or {}
    name = str(j.get("name") or "").strip()[:40]
    if not name:
        raise Bad("Name is required")
    price = to_cents(j.get("price"))
    code = code_from_fields(j)
    if code is None:                       # nothing chosen: hand out the next free number
        n = next_free_num()
        code = num_code(n) if n else None
    cur = db().execute("INSERT INTO items(name,price,code,created_at) VALUES(?,?,?,?)", (name, price, code, now()))
    iid = cur.lastrowid
    log_event("item", f"Item created: {name} {money(price)}")
    cue("account_created", "web")
    return jsonify(id=iid, num=num_of(code), code=code)


@app.patch("/api/items/<int:iid>")
@admin_required
def items_patch(iid):
    need_item(iid)
    j = request.get_json(silent=True) or {}
    d = db()
    if "name" in j:
        n = str(j["name"]).strip()[:40]
        if not n:
            raise Bad("Name is required")
        d.execute("UPDATE items SET name=? WHERE id=?", (n, iid))
    if "price" in j:
        d.execute("UPDATE items SET price=? WHERE id=?", (to_cents(j["price"]), iid))
    if "num" in j or "code" in j:
        code = code_from_fields(j, iid)
        d.execute("UPDATE items SET code=? WHERE id=?", (code, iid))
    return jsonify(ok=True)


@app.post("/api/items/<int:iid>/enroll")
@admin_required
def items_enroll(iid):
    need_item(iid)
    start_item_enroll(iid)
    return jsonify(ok=True, seconds=ENROLL_SECS)


@app.delete("/api/item-enroll")
@admin_required
def item_enroll_cancel():
    set_kv("item_enroll", "")
    return jsonify(ok=True)


@app.delete("/api/items/<int:iid>")
@admin_required
def items_delete(iid):
    it = need_item(iid)
    d = db()
    d.execute("UPDATE items SET status='closed', code=NULL WHERE id=?", (iid,))
    d.execute("DELETE FROM cart WHERE item_id=?", (iid,))
    log_event("item", f"Item deleted: {it['name']}")
    return jsonify(ok=True)


@app.post("/api/scan")
@admin_required
def api_scan():
    """A code read by the camera (handwritten number, barcode or QR), a USB scanner, or typed in."""
    j = request.get_json(silent=True) or {}
    code = code_norm(j.get("code"))
    if not code:
        raise Bad("That code is not valid")
    set_kv("last_tap", json.dumps({"uid": code, "ts": now()}))
    r = item_flow(code)
    if r is None:
        cue("unknown_card", "web")
        n = num_of(code)
        raise Bad(f"No item has the number {n}. Set it up in the Items tab." if n
                  else "Unknown code. Register the item in the Items tab first.", 404)
    if r["result"] == "busy":
        raise Bad("Finish or cancel the current charge first", 409)
    if r["result"] == "duplicate":
        raise Bad("That code is already in use", 409)
    return jsonify(ok=True, **r)


# ============================== ADMIN: CART ================================
@app.post("/api/cart/add")
@admin_required
def cart_add_api():
    j = request.get_json(silent=True) or {}
    need_idle()
    it = need_item(int(j.get("item_id", 0)))
    delta = int(j.get("delta", 1))
    if delta == 0:
        raise Bad("Bad request")
    q = cart_change(it["id"], delta)
    if delta > 0:
        cue("item_added", info=str(cart_json()["count"]))
    else:
        cue("item_removed", "reader,web")
    return jsonify(ok=True, qty=q)


@app.post("/api/cart/clear")
@admin_required
def cart_clear_api():
    cart_clear()
    return jsonify(ok=True)


@app.post("/api/cart/checkout")
@admin_required
def cart_checkout_api():
    return jsonify(id=cart_checkout())


# ============================ ADMIN: CHARGES ===============================
@app.post("/api/charges")
@admin_required
def charge_create():
    j = request.get_json(silent=True) or {}
    amt = to_cents(j.get("amount"))
    memo = str(j.get("memo") or "").strip()[:40]
    t = now()
    cid = secrets.token_hex(4)
    with tx() as c:
        c.execute("UPDATE charges SET status='cancelled', reason='Replaced by a new charge', finished_at=? "
                  "WHERE status IN ('pending','need_pin')", (t,))
        c.execute("INSERT INTO charges(id,amount,memo,status,created_at,expires_at,items) VALUES(?,?,?,?,?,?,0)",
                  (cid, amt, memo, "pending", t, t + get_settings()["timeout"]))
    set_kv("flash", "")
    log_event("charge", f"Charge {money(amt)} sent to terminal" + (f" - {memo}" if memo else ""))
    cue("charge_new")
    return jsonify(id=cid)


@app.post("/api/charges/<cid>/cancel")
@admin_required
def charge_cancel(cid):
    with tx() as c:
        cur = c.execute("UPDATE charges SET status='cancelled', reason='Cancelled', finished_at=? "
                        "WHERE id=? AND status IN ('pending','need_pin')", (now(), cid))
    if cur.rowcount > 0:
        cue("cancelled")
    log_event("cancel", "Charge cancelled")
    return jsonify(ok=True)


# ========================== ADMIN: TRANSACTIONS ============================
def _tx_query(limit):
    where, args = [], []
    t = request.args.get("type")
    if t:
        where.append("t.type=?")
        args.append(t)
    aid = request.args.get("account_id")
    if aid:
        where.append("t.account_id=?")
        args.append(int(aid))
    q = (request.args.get("q") or "").strip()
    if q:
        where.append("(a.name LIKE ? OR t.memo LIKE ?)")
        args += [f"%{q}%", f"%{q}%"]
    sql = TX_SELECT + (" WHERE " + " AND ".join(where) if where else "") + " ORDER BY t.id DESC LIMIT ?"
    return db().execute(sql, args + [limit]).fetchall()


@app.get("/api/transactions")
@admin_required
def tx_list():
    limit = max(1, min(int(request.args.get("limit", 150)), 1000))
    return jsonify([tx_json(r) for r in _tx_query(limit)])


@app.get("/api/transactions.csv")
@admin_required
def tx_csv():
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["id", "time_utc", "account", "type", "amount", "balance_after", "memo"])
    for r in _tx_query(10000):
        w.writerow([r["id"], time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime(r["ts"])), r["account_name"] or "",
                    r["type"], f"{r['amount'] / 100:.2f}", f"{r['balance_after'] / 100:.2f}", r["memo"] or ""])
    return Response(out.getvalue(), mimetype="text/csv",
                    headers={"Content-Disposition": "attachment; filename=orbit-transactions.csv"})


@app.post("/api/transactions/<int:tid>/refund")
@admin_required
def tx_refund(tid):
    with tx() as c:
        t = c.execute("SELECT * FROM transactions WHERE id=?", (tid,)).fetchone()
        if not t or t["type"] != "payment":
            raise Bad("Only payments can be refunded")
        if t["refunded"]:
            raise Bad("Already refunded")
        c.execute("UPDATE transactions SET refunded=1 WHERE id=?", (tid,))
        apply_balance(c, t["account_id"], -t["amount"], "refund", f"Refund of #{tid}")
    log_event("refund", f"Refunded {money(-t['amount'])}")
    cue("refund", "web")
    return jsonify(ok=True)


# ============================ ADMIN: SETTINGS ==============================
@app.get("/api/settings")
@admin_required
def settings_get():
    warns = []
    if ADMIN_PASSWORD == DEFAULT_ADMIN_PW:
        warns.append("You are still using the default admin password. Change ADMIN_PASSWORD in app.py.")
    if DEVICE_KEY == DEFAULT_DEVICE_KEY:
        warns.append("You are still using the default device key. Change DEVICE_KEY in app.py and in both .ino files.")
    s = get_settings()
    s.update(server_host=request.host, device_key=DEVICE_KEY, warnings=warns)
    return jsonify(s)


@app.post("/api/settings")
@admin_required
def settings_set():
    j = request.get_json(silent=True) or {}
    if "merchant" in j:
        m = str(j["merchant"]).strip()[:24]
        if not m:
            raise Bad("Merchant name can't be empty")
        set_kv("merchant", m)
    if "timeout" in j:
        set_kv("timeout", str(max(15, min(300, int(j["timeout"])))))
    return jsonify(ok=True)


# ============================== DEVICE API =================================
@app.get("/api/ping")
@device_required
def dev_ping():
    role = request.args.get("role", "reader")
    info = {k: request.args.get(k) for k in ("rssi", "fw", "ip") if request.args.get(k)}
    touch_device(request.args.get("id", f"{role}-1"), role, info or None)
    return jsonify(ok=True, time=now())


@app.post("/api/tap")
@device_required
def dev_tap():
    j = request.get_json(silent=True) or {}
    uid = uid_norm(j.get("uid"))
    if not uid:
        raise Bad("bad uid")
    touch_device(str(j.get("device") or "reader-1")[:24], "reader")
    d = db()
    set_kv("last_tap", json.dumps({"uid": uid, "ts": now()}))
    after = cue_after_arg(j)

    def reply(**kw):
        cs, last = cues_since("reader", after)
        return jsonify(cues=cs, cue_last=last, **kw)

    # 1) linking a card to an account?
    en = get_enroll()
    if en:
        other = d.execute("SELECT name FROM accounts WHERE uid=? AND id!=? AND status!='closed'",
                          (uid, en["account_id"])).fetchone()
        used = item_by_code(uid)
        if other or used:
            nm = other["name"] if other else used["name"]
            log_event("tap_unknown", f"Card already linked to {nm}")
            cue("duplicate")
            return reply(result="duplicate", name=nm)
        acc = d.execute("SELECT * FROM accounts WHERE id=? AND status!='closed'", (en["account_id"],)).fetchone()
        if acc:
            d.execute("UPDATE accounts SET uid=? WHERE id=?", (uid, acc["id"]))
            set_kv("enroll", "")
            log_event("enroll", f"Card {mask_uid(uid)} linked to {acc['name']}")
            cue("enrolled")
            return reply(result="enrolled", name=acc["name"])
        set_kv("enroll", "")

    # 2) an item tag (register it, or add it to the cart)?
    r = item_flow(uid)
    if r is not None:
        return reply(**r)

    acc = d.execute("SELECT * FROM accounts WHERE uid=? AND status!='closed'", (uid,)).fetchone()
    ch = active_charge()
    if not acc:
        log_event("tap_unknown", f"Unknown card {mask_uid(uid)}")
        if ch:
            set_flash("error", "Card not recognised")
        cue("unknown_card")
        return reply(result="unknown")
    if not ch:
        log_event("tap", f"{acc['name']} tapped their card")
        cue("known_card")
        return reply(result="known", name=acc["name"])

    # 3) a charge is waiting
    if acc["status"] != "active":
        with tx() as c:
            finish_charge(c, ch["id"], "declined", "Card is frozen", acc["id"])
        log_event("declined", f"{acc['name']} declined (frozen)")
        cue("declined_frozen")
        return reply(result="declined", reason="Card is frozen", name=acc["name"])
    if acc["locked_until"] > now():
        with tx() as c:
            finish_charge(c, ch["id"], "declined", "PIN locked, try later", acc["id"])
        log_event("declined", f"{acc['name']} declined (PIN locked)")
        cue("declined_locked")
        return reply(result="declined", reason="PIN locked", name=acc["name"])
    if ch["status"] == "need_pin" and ch["account_id"] == acc["id"]:
        cue("pin_needed")
        return reply(result="pin", name=acc["name"])
    if acc["pin_hash"]:
        d.execute("UPDATE charges SET status='need_pin', account_id=? WHERE id=?", (acc["id"], ch["id"]))
        d.execute("UPDATE accounts SET failed_pins=0 WHERE id=? AND locked_until<?", (acc["id"], now()))
        log_event("pin", f"{acc['name']} tapped - waiting for PIN")
        cue("pin_needed")
        return reply(result="pin", name=acc["name"])
    status, reason, bal = settle(ch["id"], acc["id"])      # settle() adds the approved / declined cue
    return reply(result=status, reason=reason, name=acc["name"], balance=bal)


@app.get("/api/terminal/state")
@device_required
def dev_terminal_state():
    touch_device(request.args.get("id", "terminal-1"), "terminal")
    v = terminal_view()
    cs, last = cues_since("terminal", cue_after_arg())     # terminal sketch can use these later
    v["cues"], v["cue_last"] = cs, last
    return jsonify(v)


@app.post("/api/terminal/pin")
@device_required
def dev_terminal_pin():
    j = request.get_json(silent=True) or {}
    pin = str(j.get("pin") or "")
    ch = active_charge()
    if not ch or ch["status"] != "need_pin" or ch["id"] != j.get("charge_id"):
        return jsonify(ok=False, status="none")
    acc = db().execute("SELECT * FROM accounts WHERE id=?", (ch["account_id"],)).fetchone()
    if not acc or not acc["pin_hash"]:
        return jsonify(ok=False, status="none")
    if acc["locked_until"] > now():
        with tx() as c:
            finish_charge(c, ch["id"], "declined", "PIN locked, try later", acc["id"])
        cue("declined_locked")
        return jsonify(ok=False, status="declined")
    if re.fullmatch(r"\d{4}", pin) and check_password_hash(acc["pin_hash"], pin):
        db().execute("UPDATE accounts SET failed_pins=0, locked_until=0 WHERE id=?", (acc["id"],))
        cue("processing", "reader,terminal")                # PIN accepted -> "processing" blip
        status, _r, _b = settle(ch["id"], acc["id"])        # then approved / declined cue
        return jsonify(ok=status == "approved", status=status)
    fails = acc["failed_pins"] + 1
    if fails >= MAX_PIN_TRIES:
        db().execute("UPDATE accounts SET failed_pins=0, locked_until=? WHERE id=?", (now() + PIN_LOCK_SECS, acc["id"]))
        with tx() as c:
            finish_charge(c, ch["id"], "declined", "Too many wrong PINs", acc["id"])
        log_event("declined", f"{acc['name']} locked after wrong PINs")
        cue("declined_locked")
        return jsonify(ok=False, status="declined")
    db().execute("UPDATE accounts SET failed_pins=? WHERE id=?", (fails, acc["id"]))
    left = MAX_PIN_TRIES - fails
    set_flash("error", f"Wrong PIN - {left} {'try' if left == 1 else 'tries'} left")
    log_event("pin", f"Wrong PIN for {acc['name']}")
    cue("pin_wrong", "reader,terminal", str(left))
    return jsonify(ok=False, status="wrong", attempts_left=left)


@app.post("/api/terminal/cancel")
@device_required
def dev_terminal_cancel():
    j = request.get_json(silent=True) or {}
    with tx() as c:
        cur = c.execute("UPDATE charges SET status='cancelled', reason='Cancelled at terminal', finished_at=? "
                        "WHERE id=? AND status IN ('pending','need_pin')", (now(), j.get("charge_id")))
    if cur.rowcount > 0:
        cue("cancelled")
    log_event("cancel", "Charge cancelled at the terminal")
    return jsonify(ok=True)


@app.post("/api/terminal/checkout")
@device_required
def dev_terminal_checkout():
    return jsonify(ok=True, id=cart_checkout())


@app.post("/api/terminal/clear")
@device_required
def dev_terminal_clear():
    cart_clear()
    return jsonify(ok=True)


@app.get("/api/cues")
@device_required
def dev_cues():
    role = request.args.get("role", "reader")
    if role not in ("reader", "terminal"):
        role = "reader"
    touch_device(request.args.get("id", f"{role}-1"), role)   # polling doubles as the heartbeat
    cs, last = cues_since(role, cue_after_arg())
    return jsonify(cues=cs, cue_last=last)


# ============================== FRONT END ==================================
@app.get("/")
def index():
    return Response(PAGE, mimetype="text/html", headers={"Cache-Control": "no-cache"})


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#070b16">
<title>Orbit Pay</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Cdefs%3E%3ClinearGradient id='g' x1='0' y1='0' x2='1' y2='1'%3E%3Cstop offset='0' stop-color='%237c6cff'/%3E%3Cstop offset='1' stop-color='%2322d3ee'/%3E%3C/linearGradient%3E%3C/defs%3E%3Crect width='64' height='64' rx='16' fill='url(%23g)'/%3E%3Ccircle cx='32' cy='32' r='11' fill='none' stroke='white' stroke-width='5'/%3E%3C/svg%3E">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&display=swap">
<style>
:root{--bg:#070b16;--card:rgba(255,255,255,.045);--card2:rgba(255,255,255,.07);--line:rgba(255,255,255,.09);--text:#e9edf9;--mut:#8b95b5;--acc:#7c6cff;--acc2:#22d3ee;--ok:#34d399;--bad:#fb7185;--warn:#fbbf24;--r:18px}
*{box-sizing:border-box;margin:0;padding:0}
html,body{min-height:100%}
body{font-family:Inter,ui-sans-serif,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:var(--bg);color:var(--text);-webkit-font-smoothing:antialiased;font-size:15px;line-height:1.45;overflow-x:hidden}
body:before{content:"";position:fixed;inset:0;z-index:-1;background:radial-gradient(1100px 600px at 8% -8%,rgba(124,108,255,.22),transparent 60%),radial-gradient(900px 520px at 100% 0,rgba(34,211,238,.13),transparent 55%),radial-gradient(900px 600px at 50% 125%,rgba(236,72,153,.09),transparent 60%)}
button{font:inherit;color:inherit;cursor:pointer;border:0;background:none}
input,select{font:inherit;color:inherit}
[hidden]{display:none!important}
.mut{color:var(--mut)}.ok{color:var(--ok)}.bad{color:var(--bad)}
.ic{width:18px;height:18px;flex:none}
.grad{background:linear-gradient(135deg,#fff,#b9b2ff 50%,var(--acc2));-webkit-background-clip:text;background-clip:text;color:transparent}

/* ---------- layout ---------- */
#app{display:grid;grid-template-columns:240px minmax(0,1fr);min-height:100vh}
.side{position:sticky;top:0;height:100vh;padding:22px 16px;border-right:1px solid var(--line);display:flex;flex-direction:column;gap:4px;background:rgba(7,11,22,.55);backdrop-filter:blur(16px)}
.brand{display:flex;align-items:center;gap:11px;font-weight:800;font-size:20px;letter-spacing:-.03em;padding:4px 10px 22px}
.logo{width:36px;height:36px;border-radius:12px;background:linear-gradient(135deg,var(--acc),var(--acc2));display:grid;place-items:center;box-shadow:0 10px 28px rgba(124,108,255,.5)}
.logo svg{width:20px;height:20px}
.nav{display:flex;flex-direction:column;gap:4px}
.nav button{display:flex;align-items:center;gap:12px;width:100%;padding:11px 13px;border-radius:13px;color:var(--mut);font-weight:600;transition:.18s;text-align:left}
.nav button:hover{background:var(--card);color:var(--text)}
.nav button.on{background:linear-gradient(135deg,rgba(124,108,255,.25),rgba(34,211,238,.1));color:#fff;box-shadow:inset 0 0 0 1px rgba(124,108,255,.4)}
.side .sp{flex:1}
.mini{font-size:12px;color:var(--mut);padding:0 12px 10px}
main{padding:28px 34px 70px;max-width:1320px;width:100%}
.top{display:flex;justify-content:space-between;align-items:center;margin-bottom:24px;gap:14px;flex-wrap:wrap}
.top h1{font-size:28px;letter-spacing:-.03em;font-weight:800}
.pills{display:flex;gap:8px;flex-wrap:wrap}
.pill{display:inline-flex;align-items:center;gap:8px;padding:7px 13px;border-radius:99px;background:var(--card);border:1px solid var(--line);font-size:12.5px;font-weight:600;color:var(--mut)}
.dot{width:8px;height:8px;border-radius:50%;background:#64748b;display:inline-block;flex:none}
.dot.on{background:var(--ok);box-shadow:0 0 0 4px rgba(52,211,153,.16);animation:beat 2s infinite}
.dot.off{background:var(--bad)}
.view{animation:rise .35s cubic-bezier(.2,.8,.2,1)}
@keyframes rise{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:none}}
@keyframes beat{50%{box-shadow:0 0 0 7px rgba(52,211,153,0)}}

.panel{background:linear-gradient(180deg,rgba(255,255,255,.058),rgba(255,255,255,.024));border:1px solid var(--line);border-radius:var(--r);padding:20px;backdrop-filter:blur(10px)}
.panel h3{font-size:14px;font-weight:700;letter-spacing:.01em}
.ph{display:flex;justify-content:space-between;align-items:center;margin-bottom:14px;gap:10px}
.kpis{display:grid;grid-template-columns:repeat(4,1fr);gap:16px;margin-bottom:16px}
.kpi{position:relative;overflow:hidden}
.kpi .lab{font-size:12.5px;color:var(--mut);font-weight:600;display:flex;align-items:center;gap:8px}
.kpi .val{font-size:30px;font-weight:800;letter-spacing:-.03em;margin-top:6px;font-variant-numeric:tabular-nums}
.kpi:after{content:"";position:absolute;right:-30px;top:-30px;width:110px;height:110px;border-radius:50%;background:radial-gradient(circle,rgba(124,108,255,.28),transparent 70%)}
.kpi:nth-child(2):after{background:radial-gradient(circle,rgba(34,211,238,.25),transparent 70%)}
.kpi:nth-child(3):after{background:radial-gradient(circle,rgba(52,211,153,.22),transparent 70%)}
.kpi:nth-child(4):after{background:radial-gradient(circle,rgba(236,72,153,.22),transparent 70%)}
.grid2{display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr);gap:16px;margin-bottom:16px}
.cards-row{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:18px}

/* ---------- buttons / forms ---------- */
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;padding:10px 16px;border-radius:12px;font-weight:700;background:var(--card2);border:1px solid var(--line);transition:.18s;white-space:nowrap}
.btn:hover{background:rgba(255,255,255,.11);transform:translateY(-1px)}
.btn.primary{background:linear-gradient(135deg,var(--acc),#5b8cff 60%,var(--acc2));border:0;box-shadow:0 10px 28px rgba(124,108,255,.38);color:#fff}
.btn.primary:hover{filter:brightness(1.1)}
.btn.danger{color:var(--bad)}
.btn.sm{padding:7px 12px;font-size:13px;border-radius:10px}
.btn.big{padding:16px 22px;font-size:16px;border-radius:15px;width:100%}
.btn:disabled{opacity:.4;pointer-events:none}
.fld{display:block;margin-bottom:14px}
.fld span{display:block;font-size:12.5px;color:var(--mut);font-weight:600;margin-bottom:6px}
.fld input,.search input,.memo{width:100%;padding:12px 14px;border-radius:12px;background:rgba(255,255,255,.05);border:1px solid var(--line);outline:0;transition:.15s}
.fld input:focus,.search input:focus,.memo:focus{border-color:var(--acc);box-shadow:0 0 0 4px rgba(124,108,255,.18)}
.chk{display:flex;align-items:center;gap:10px;font-size:14px;margin:6px 0 14px;color:var(--text)}
.chk input{width:18px;height:18px;accent-color:var(--acc)}
.search{position:relative;flex:1;min-width:200px;max-width:380px}
.search .ic{position:absolute;left:13px;top:50%;transform:translateY(-50%);color:var(--mut)}
.search input{padding-left:40px}
.toolbar{display:flex;gap:12px;align-items:center;flex-wrap:wrap;margin-bottom:18px}
.toolbar .sp{flex:1}
.seg{display:inline-flex;background:var(--card);border:1px solid var(--line);border-radius:12px;padding:3px;gap:2px;flex-wrap:wrap}
.seg button{padding:7px 13px;border-radius:9px;font-size:13px;font-weight:700;color:var(--mut)}
.seg button.on{background:var(--card2);color:#fff;box-shadow:inset 0 0 0 1px rgba(255,255,255,.1)}

/* ---------- bank cards ---------- */
.bcard{position:relative;aspect-ratio:1.586;border-radius:20px;padding:18px 20px;display:flex;flex-direction:column;justify-content:space-between;color:#fff;overflow:hidden;cursor:pointer;transition:transform .25s,box-shadow .25s;box-shadow:0 18px 40px rgba(0,0,0,.45)}
.bcard:hover{transform:translateY(-5px) rotate(-.5deg);box-shadow:0 26px 50px rgba(0,0,0,.55)}
.bcard:before{content:"";position:absolute;inset:0;background:radial-gradient(420px 210px at 92% -12%,rgba(255,255,255,.3),transparent 60%);pointer-events:none}
.bcard:after{content:"";position:absolute;width:260px;height:260px;border-radius:50%;border:34px solid rgba(255,255,255,.06);right:-90px;bottom:-130px}
.bcard .row{display:flex;justify-content:space-between;align-items:center}
.bcard .chip{width:40px;height:29px;border-radius:7px;background:linear-gradient(135deg,#fde68a,#c99a1e);box-shadow:inset 0 0 0 1px rgba(0,0,0,.15)}
.bcard .cl{opacity:.85}
.bcard .bal{font-size:27px;font-weight:800;letter-spacing:-.02em;font-variant-numeric:tabular-nums}
.bcard .nm{font-weight:600;opacity:.92;font-size:14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.bcard .sm{font-size:12px;opacity:.8;letter-spacing:.08em;font-weight:600}
.g0{background:linear-gradient(135deg,#6d5dfc,#3b82f6)}.g1{background:linear-gradient(135deg,#ec4899,#8b5cf6)}.g2{background:linear-gradient(135deg,#06b6d4,#3b82f6)}.g3{background:linear-gradient(135deg,#f59e0b,#ef4444)}.g4{background:linear-gradient(135deg,#10b981,#0ea5e9)}.g5{background:linear-gradient(135deg,#475569,#1e293b)}
.bcard.frozen{filter:grayscale(.85) brightness(.78)}
.add-card{border:2px dashed var(--line);background:transparent;box-shadow:none;color:var(--mut);align-items:center;justify-content:center;gap:10px;font-weight:700}
.add-card:before,.add-card:after{display:none}
.add-card:hover{color:#fff;border-color:var(--acc)}

/* ---------- chart / feed ---------- */
#chart svg{width:100%;height:auto;display:block;overflow:visible}
.bar{transition:height .7s cubic-bezier(.2,.8,.2,1),y .7s cubic-bezier(.2,.8,.2,1)}
.feed{display:flex;flex-direction:column;max-height:300px;overflow:auto;margin:0 -6px}
.fi{display:flex;gap:12px;padding:10px 8px;border-radius:12px;align-items:flex-start;animation:rise .3s}
.fi:hover{background:var(--card)}
.fi .fd{width:9px;height:9px;border-radius:50%;margin-top:6px;background:var(--acc);flex:none}
.fi .ft{flex:1;font-size:14px}.fi .fa{font-size:12px;color:var(--mut);white-space:nowrap}
.fd.ok{background:var(--ok)}.fd.bad{background:var(--bad)}.fd.warn{background:var(--warn)}.fd.cy{background:var(--acc2)}.fd.mu{background:#64748b}
.empty{color:var(--mut);text-align:center;padding:30px 10px;font-size:14px}

/* ---------- tables ---------- */
.twrap{overflow-x:auto}
.tbl{width:100%;border-collapse:collapse;min-width:560px}
.tbl th{text-align:left;color:var(--mut);font-size:11.5px;font-weight:700;text-transform:uppercase;letter-spacing:.07em;padding:10px 12px}
.tbl td{padding:13px 12px;border-top:1px solid var(--line);font-size:14px;vertical-align:middle}
.tbl tr:hover td{background:rgba(255,255,255,.02)}
.tbl .r{text-align:right;font-variant-numeric:tabular-nums}
.bdg{display:inline-block;padding:3px 10px;border-radius:99px;font-size:11.5px;font-weight:700;text-transform:capitalize}
.b-payment{background:rgba(124,108,255,.18);color:#b9b1ff}.b-topup{background:rgba(52,211,153,.16);color:#6ee7b7}.b-withdrawal{background:rgba(251,191,36,.16);color:#fcd34d}.b-refund{background:rgba(34,211,238,.16);color:#67e8f9}
.amt-neg{color:#fda4af}.amt-pos{color:#6ee7b7}

/* ---------- POS / terminal ---------- */
.tgrid{display:grid;grid-template-columns:minmax(0,1fr) 360px;gap:20px;align-items:start}
.pos{position:relative}
.pos-amt{font-size:60px;font-weight:800;letter-spacing:-.04em;text-align:center;padding:10px 0 4px;font-variant-numeric:tabular-nums}
.pos-amt.zero{color:#4a5578}
.chips{display:flex;gap:8px;justify-content:center;margin:6px 0 14px;flex-wrap:wrap}
.chips button{padding:7px 14px;border-radius:99px;background:var(--card);border:1px solid var(--line);font-weight:700;font-size:13px;color:var(--mut);transition:.15s}
.chips button:hover{color:#fff;border-color:var(--acc)}
.keypad{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;margin:14px 0}
.keypad button{padding:17px 0;border-radius:15px;font-size:22px;font-weight:700;background:var(--card);border:1px solid var(--line);transition:.12s}
.keypad button:hover{background:var(--card2)}
.keypad button:active{transform:scale(.94);background:rgba(124,108,255,.25)}
.lock{position:absolute;inset:-1px;border-radius:var(--r);background:rgba(8,12,26,.9);backdrop-filter:blur(8px);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;text-align:center;padding:20px;z-index:3;animation:fade .25s}
.lock .big-amt{font-size:48px;font-weight:800;letter-spacing:-.03em}
.status-chip{padding:8px 16px;border-radius:99px;font-weight:700;font-size:14px;display:inline-flex;gap:9px;align-items:center}
.sc-wait{background:rgba(124,108,255,.18);color:#c4bcff}.sc-ok{background:rgba(52,211,153,.18);color:#6ee7b7}.sc-bad{background:rgba(251,113,133,.18);color:#fda4af}
.spin{width:14px;height:14px;border-radius:50%;border:2.5px solid currentColor;border-right-color:transparent;animation:rot .8s linear infinite}
@keyframes rot{to{transform:rotate(360deg)}}

/* ---------- register / items ---------- */
.igrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:12px}
.tile{display:flex;flex-direction:column;gap:6px;justify-content:space-between;text-align:left;min-height:92px;padding:14px;border-radius:16px;background:var(--card);border:1px solid var(--line);transition:.15s}
.tile:hover{border-color:var(--acc);transform:translateY(-2px);background:var(--card2)}
.tile:active{transform:scale(.96)}
.tile b{font-size:15px;line-height:1.25}
.tile .pr{color:var(--acc2);font-weight:800;font-variant-numeric:tabular-nums}
.tile .tg{font-size:11px;color:var(--mut);font-weight:600}
.cart-line{display:flex;align-items:center;gap:10px;padding:11px 0;border-top:1px solid var(--line)}
.cart-line .cn{flex:1;min-width:0;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.cart-line .cp{font-variant-numeric:tabular-nums;font-weight:700;min-width:70px;text-align:right}
.qty{display:inline-flex;align-items:center;gap:8px;font-weight:700}
.qty button{width:28px;height:28px;border-radius:9px;background:var(--card2);border:1px solid var(--line);font-weight:800;line-height:1}
.qty button:hover{border-color:var(--acc)}
.cart-total{display:flex;justify-content:space-between;align-items:baseline;margin:14px 0 6px;font-weight:800}
.cart-total span:last-child{font-size:34px;letter-spacing:-.03em;font-variant-numeric:tabular-nums}
.cart-act{display:grid;grid-template-columns:1fr 2fr;gap:10px;margin-top:12px}
.bump{animation:bump .35s}
@keyframes bump{40%{transform:scale(1.06)}}

/* ---------- numbers + camera ---------- */
.numtag{display:inline-block;min-width:44px;text-align:center;padding:3px 12px;border-radius:9px;background:#f4f4f0;color:#111;font-weight:800;font-size:20px;letter-spacing:.02em}
.bars{display:inline-flex;align-items:stretch;gap:4px;height:22px;vertical-align:middle;padding:4px 7px;border-radius:7px;background:#f4f4f0}
.bars i{display:block;width:3px;background:#111;border-radius:1px}
.cambox{position:relative;border-radius:16px;overflow:hidden;margin-bottom:14px;background:#000;max-width:560px;border:1px solid var(--line)}
.cambox video{width:100%;display:block}
.camband{position:absolute;left:0;right:0;top:30%;height:40%;border:2px solid var(--ok);box-shadow:0 0 0 9999px rgba(0,0,0,.38);pointer-events:none}
.camband.hit{border-color:#fff;background:rgba(52,211,153,.25)}
.camtip{position:absolute;left:0;right:0;bottom:8px;text-align:center;font-size:12.5px;font-weight:700;text-shadow:0 1px 4px #000}
.camnum{position:absolute;left:10px;top:10px;padding:4px 11px;border-radius:99px;background:rgba(0,0,0,.6);font-weight:800;font-size:13px}

.device{width:340px;max-width:100%;margin:0 auto;padding:13px;border-radius:40px;background:linear-gradient(160deg,#222c4e,#0a0f20);box-shadow:0 30px 70px rgba(0,0,0,.6),inset 0 0 0 1px rgba(255,255,255,.12),inset 0 2px 0 rgba(255,255,255,.1)}
.dwrap{width:314px;height:471px;border-radius:26px;overflow:hidden;position:relative;background:#050914;box-shadow:inset 0 0 0 1px rgba(255,255,255,.06)}
.dscreen{position:absolute;left:0;top:0;width:320px;height:480px;transform:scale(.98125);transform-origin:0 0;background:linear-gradient(180deg,#0b1226,#070b16);display:flex;flex-direction:column;overflow:hidden}
.ts-head{height:46px;display:flex;justify-content:space-between;align-items:center;padding:0 18px;font-size:13px;color:var(--mut);font-weight:700;letter-spacing:.02em;flex:none}
.ts-head .dot{margin-right:6px}
.ts-body{flex:1;display:flex;flex-direction:column;align-items:center;padding:10px 20px 18px;text-align:center}
.ts-lab{font-size:12px;letter-spacing:.2em;color:var(--mut);font-weight:700;margin-top:6px}
.ts-amt{font-size:58px;font-weight:800;letter-spacing:-.04em;line-height:1.1;margin-top:4px;font-variant-numeric:tabular-nums}
.ts-memo{font-size:15px;color:var(--mut);height:22px;margin-top:2px}
.ts-tap{font-size:20px;font-weight:700;margin-top:4px}
.ts-bar{width:70%;height:5px;border-radius:5px;background:rgba(255,255,255,.1);margin-top:14px;overflow:hidden}
.ts-bar i{display:block;height:100%;background:linear-gradient(90deg,var(--acc),var(--acc2));border-radius:5px;transition:width 1s linear}
.ts-cancel{margin-top:auto;width:100%;padding:13px;border-radius:14px;border:1.5px solid rgba(255,255,255,.18);font-weight:700;color:var(--mut)}
.ts-flash{position:absolute;left:16px;right:16px;top:52px;padding:12px;border-radius:14px;background:rgba(251,113,133,.95);color:#fff;font-weight:700;text-align:center;font-size:15px;animation:pop .3s}
.ts-row{display:flex;justify-content:space-between;gap:10px;padding:9px 0;border-bottom:1px solid rgba(255,255,255,.08);font-size:15px;width:100%;text-align:left}
.ts-row span{overflow:hidden;white-space:nowrap;text-overflow:ellipsis}
.waves{width:112px;height:112px;margin:14px 0 4px}
.waves path{opacity:.2;animation:wv 1.8s infinite}
.waves .w2{animation-delay:.22s}.waves .w3{animation-delay:.44s}
@keyframes wv{0%,100%{opacity:.15}35%{opacity:1}}
.ts-dots{display:flex;gap:16px;margin:16px 0 6px}
.ts-dots i{width:18px;height:18px;border-radius:50%;border:2px solid rgba(255,255,255,.3)}
.ts-kp{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;width:100%;margin-top:14px;opacity:.5}
.ts-kp b{padding:12px 0;border-radius:12px;background:rgba(255,255,255,.07);font-size:20px}
.ts-circle{width:128px;height:128px;border-radius:50%;display:grid;place-items:center;margin:30px 0 18px;animation:pop .5s cubic-bezier(.2,1.4,.3,1)}
.ts-circle svg{width:66px;height:66px}
.ts-circle.ok{background:radial-gradient(circle,#34d399,#059669);box-shadow:0 0 60px rgba(52,211,153,.5)}
.ts-circle.no{background:radial-gradient(circle,#fb7185,#e11d48);box-shadow:0 0 60px rgba(251,113,133,.45)}
.ts-title{font-size:32px;font-weight:800;letter-spacing:-.02em}
.ts-sub{font-size:16px;color:var(--mut);margin-top:4px}
.ts-idle-t{font-size:30px;font-weight:800;letter-spacing:-.02em;margin-top:4px}
.dcap{text-align:center;color:var(--mut);font-size:12.5px;margin-top:14px}

/* ---------- modal / toast ---------- */
.overlay{position:fixed;inset:0;background:rgba(3,6,14,.72);backdrop-filter:blur(9px);display:grid;place-items:center;z-index:50;animation:fade .2s;padding:16px}
.modal{width:min(520px,100%);max-height:92vh;overflow:auto;background:linear-gradient(180deg,#121b38,#0d1429);border:1px solid var(--line);border-radius:24px;padding:26px;animation:pop .28s cubic-bezier(.2,.9,.3,1.15);box-shadow:0 40px 90px rgba(0,0,0,.6)}
.modal h2{font-size:21px;letter-spacing:-.02em;margin-bottom:6px}
.modal>p{margin-bottom:16px;font-size:14px}
.mact{display:flex;gap:10px;justify-content:flex-end;margin-top:8px}
.mrow{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin:16px 0}
.enroll-box{display:flex;align-items:center;gap:14px;padding:16px;border-radius:16px;background:rgba(124,108,255,.12);border:1px solid rgba(124,108,255,.4);margin:14px 0}
.enroll-box>div:last-child{flex:1}
.ring{width:46px;height:46px;border-radius:50%;border:3px solid var(--acc);position:relative;flex:none}
.ring:after{content:"";position:absolute;inset:-3px;border-radius:50%;border:3px solid var(--acc);animation:ping 1.4s infinite}
@keyframes ping{from{transform:scale(1);opacity:.8}to{transform:scale(1.7);opacity:0}}
@keyframes fade{from{opacity:0}}
@keyframes pop{from{opacity:0;transform:scale(.92) translateY(10px)}}
#toasts{position:fixed;right:20px;bottom:20px;display:flex;flex-direction:column;gap:10px;z-index:80;pointer-events:none}
.toast{pointer-events:auto;min-width:240px;max-width:360px;padding:14px 16px;border-radius:14px;background:#141c38;border:1px solid var(--line);box-shadow:0 18px 40px rgba(0,0,0,.5);display:flex;gap:11px;align-items:center;font-weight:600;font-size:14px;animation:slidein .35s cubic-bezier(.2,.9,.3,1.2)}
.toast.ok{border-color:rgba(52,211,153,.5)}.toast.bad{border-color:rgba(251,113,133,.5)}
.toast.out{opacity:0;transform:translateX(20px);transition:.3s}
@keyframes slidein{from{opacity:0;transform:translateX(30px)}}
pre.code{background:rgba(0,0,0,.35);border:1px solid var(--line);border-radius:14px;padding:16px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12.5px;overflow:auto;color:#c7d2fe;position:relative;line-height:1.6}
.warn-box{background:rgba(251,191,36,.1);border:1px solid rgba(251,191,36,.4);color:#fde68a;border-radius:14px;padding:12px 16px;font-size:14px;margin-bottom:14px}
.info-box{background:rgba(34,211,238,.08);border:1px solid rgba(34,211,238,.3);color:#c8f3fb;border-radius:14px;padding:12px 16px;font-size:14px;margin-bottom:14px}
input[type=range]{width:100%;accent-color:var(--acc)}

/* ---------- login ---------- */
.login{min-height:100vh;display:grid;place-items:center;padding:20px;position:relative;overflow:hidden}
.login .orb{position:absolute;border-radius:50%;border:1px solid rgba(124,108,255,.25);animation:spin 40s linear infinite}
.login .orb:nth-child(1){width:520px;height:520px}.login .orb:nth-child(2){width:820px;height:820px;animation-duration:70s;animation-direction:reverse;border-color:rgba(34,211,238,.15)}.login .orb:nth-child(3){width:1180px;height:1180px;animation-duration:110s;border-color:rgba(255,255,255,.06)}
.login .orb:before{content:"";position:absolute;top:-6px;left:50%;width:12px;height:12px;border-radius:50%;background:var(--acc2);box-shadow:0 0 24px var(--acc2)}
@keyframes spin{to{transform:rotate(360deg)}}
.lcard{position:relative;width:min(400px,100%);padding:34px;border-radius:26px;background:linear-gradient(180deg,rgba(255,255,255,.08),rgba(255,255,255,.03));border:1px solid var(--line);backdrop-filter:blur(18px);box-shadow:0 40px 90px rgba(0,0,0,.55);text-align:center}
.lcard .logo{width:58px;height:58px;border-radius:19px;margin:0 auto 16px}.lcard .logo svg{width:30px;height:30px}
.lcard h1{font-size:28px;letter-spacing:-.03em}
.lcard p{margin:6px 0 24px}
.lcard .fld{text-align:left}
.lerr{color:var(--bad);font-size:13.5px;min-height:20px;margin-bottom:8px;font-weight:600}

.tabbar{display:none;position:fixed;left:0;right:0;bottom:0;padding:8px 4px calc(8px + env(safe-area-inset-bottom));background:rgba(9,14,30,.88);backdrop-filter:blur(18px);border-top:1px solid var(--line);z-index:30;justify-content:space-around}
.tabbar button{display:flex;flex-direction:column;align-items:center;gap:3px;font-size:10px;font-weight:700;color:var(--mut);padding:6px 4px;border-radius:12px;min-width:0}
.tabbar button.on{color:#fff}.tabbar button.on .ic{color:var(--acc2)}

@media(max-width:1100px){.tgrid{grid-template-columns:1fr}.kpis{grid-template-columns:repeat(2,1fr)}.grid2{grid-template-columns:1fr}}
@media(max-width:900px){#app{grid-template-columns:1fr}.side{display:none}.tabbar{display:flex}main{padding:20px 16px 100px}.top h1{font-size:24px}.kpi .val{font-size:25px}#toasts{left:16px;right:16px;bottom:84px}.toast{max-width:none}}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
</style>
</head>
<body>
<svg width="0" height="0" style="position:absolute"><defs><linearGradient id="wg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#7c6cff"/><stop offset="1" stop-color="#22d3ee"/></linearGradient><linearGradient id="bg1" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#8b7dff"/><stop offset="1" stop-color="#22d3ee" stop-opacity=".55"/></linearGradient></defs></svg>

<div id="login" class="login" hidden>
  <div class="orb"></div><div class="orb"></div><div class="orb"></div>
  <form class="lcard" id="lform">
    <div class="logo"><svg viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="2.4" stroke-linecap="round"><circle cx="12" cy="12" r="5"/><path d="M12 2v2M12 20v2M2 12h2M20 12h2"/></svg></div>
    <h1 class="grad">Orbit Pay</h1>
    <p class="mut">Sign in to your payment dashboard</p>
    <label class="fld"><span>Admin password</span><input id="lpw" type="password" autocomplete="current-password" placeholder="&bull;&bull;&bull;&bull;&bull;&bull;&bull;&bull;" autofocus></label>
    <div class="lerr" id="lerr"></div>
    <button class="btn primary big">Sign in</button>
  </form>
</div>

<div id="app" hidden>
  <aside class="side">
    <div class="brand"><div class="logo"><svg viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="2.4" stroke-linecap="round"><circle cx="12" cy="12" r="5"/><path d="M12 2v2M12 20v2M2 12h2M20 12h2"/></svg></div>Orbit Pay</div>
    <nav class="nav" id="nav"></nav>
    <div class="sp"></div>
    <div class="mini" id="srvtxt"></div>
    <button class="btn" id="logout"></button>
  </aside>
  <main>
    <div class="top"><h1 id="title">Overview</h1><div class="pills" id="pills"></div></div>
    <section id="view" class="view"></section>
  </main>
  <nav class="tabbar" id="tabbar"></nav>
</div>
<div id="toasts"></div>

<script>
(()=>{
const $=(s,r=document)=>r.querySelector(s), $$=(s,r=document)=>[...r.querySelectorAll(s)];
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const money=c=>(c<0?'-':'')+'$'+(Math.abs(c)/100).toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:2});
const MAXN=999;
const I={
home:'<path d="M3 11l9-8 9 8v10a1 1 0 0 1-1 1h-5v-7H9v7H4a1 1 0 0 1-1-1z"/>',
card:'<rect x="2" y="5" width="20" height="14" rx="2"/><path d="M2 10h20"/>',
users:'<path d="M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M23 21v-2a4 4 0 0 0-3-3.87M16 3.13a4 4 0 0 1 0 7.75"/>',
list:'<path d="M8 6h13M8 12h13M8 18h13M3 6h.01M3 12h.01M3 18h.01"/>',
sliders:'<path d="M4 21v-7M4 10V3M12 21v-9M12 8V3M20 21v-5M20 12V3M1 14h6M9 8h6M17 16h6"/>',
out:'<path d="M9 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h4M16 17l5-5-5-5M21 12H9"/>',
plus:'<path d="M12 5v14M5 12h14"/>',
x:'<path d="M18 6L6 18M6 6l12 12"/>',
check:'<path d="M20 6L9 17l-5-5"/>',
lock:'<rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/>',
trash:'<path d="M3 6h18M8 6V4h8v2M19 6l-1 14H6L5 6"/>',
dl:'<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4M7 10l5 5 5-5M12 15V3"/>',
search:'<circle cx="11" cy="11" r="7"/><path d="M21 21l-4.3-4.3"/>',
pause:'<rect x="6" y="4" width="4" height="16"/><rect x="14" y="4" width="4" height="16"/>',
play:'<path d="M6 4l14 8-14 8z"/>',
nfc:'<path d="M8.5 8.5a5 5 0 0 1 0 7M12 6a9 9 0 0 1 0 12M15.5 3.5a13 13 0 0 1 0 17"/>',
undo:'<path d="M3 7v6h6M3 13a9 9 0 1 0 3-7.7L3 8"/>',
copy:'<rect x="9" y="9" width="13" height="13" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/>',
up:'<path d="M12 19V5M5 12l7-7 7 7"/>',down:'<path d="M12 5v14M19 12l-7 7-7-7"/>',
wallet:'<path d="M20 12V8a2 2 0 0 0-2-2H5a2 2 0 0 1 0-4h13M3 6v12a2 2 0 0 0 2 2h14a2 2 0 0 0 2-2v-4"/><path d="M17 14h.01"/>',
bolt:'<path d="M13 2L3 14h9l-1 8 10-12h-9z"/>',
cal:'<rect x="3" y="4" width="18" height="18" rx="2"/><path d="M16 2v4M8 2v4M3 10h18"/>',
cart:'<circle cx="9" cy="21" r="1"/><circle cx="20" cy="21" r="1"/><path d="M1 1h4l2.7 13.4a2 2 0 0 0 2 1.6h9.7a2 2 0 0 0 2-1.6L23 6H6"/>',
tag:'<path d="M20.6 13.4l-7.2 7.2a2 2 0 0 1-2.8 0L2 12V2h10l8.6 8.6a2 2 0 0 1 0 2.8z"/><path d="M7 7h.01"/>',
cam:'<path d="M23 19a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4l2-3h6l2 3h4a2 2 0 0 1 2 2z"/><circle cx="12" cy="13" r="4"/>'
};
const ic=(n,c='')=>`<svg class="ic ${c}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">${I[n]}</svg>`;

let S=null, authed=false, view='overview', skew=0, prevCharge=null, lastCue=-1, prevIE=null;

/* ---------- sounds (glass-bell voice with a soft echo, same as the NFC reader) ---------- */
const SND=(()=>{
  let ctx=null,muted=false;
  try{muted=localStorage.getItem('orbit_mute')==='1'}catch(e){}
  const ensure=()=>{
    if(!ctx){const A=window.AudioContext||window.webkitAudioContext;if(!A)return null;ctx=new A()}
    if(ctx.state==='suspended')ctx.resume();return ctx};
  // [startMs, Hz, ringMs, loudness 0-1, brightness 0-1]
  const P={
    charge_new:[[0,1760,200,.5,.4],[130,2349,420,.55,.4]],
    processing:[[0,1319,70,.45,.25],[80,1568,90,.5,.25]],
    pin_needed:[[0,1175,220,.65,.45],[120,1568,380,.75,.45]],
    pin_wrong:[[0,1175,150,.7,.2],[130,988,300,.75,.15]],
    approved:[[0,1047,300,.7,.65],[90,1319,300,.7,.65],[180,1568,350,.8,.65],[270,2093,800,.9,.7]],
    enrolled:[[0,1047,260,.72,.6],[120,1319,260,.78,.6],[240,1568,300,.82,.6],[360,2093,700,.88,.55]],
    item_linked:[[0,1319,150,.7,.5],[85,1760,150,.75,.5],[170,2349,180,.8,.5],[255,2637,650,.85,.55]],
    known_card:[[0,1568,380,.8,.55]],
    unknown_card:[[0,988,140,.7,.2],[150,740,380,.75,.15]],
    declined:[[0,1319,200,.8,.25],[140,880,420,.85,.15]],
    declined_funds:[[0,1319,150,.75,.25],[120,1047,150,.75,.2],[240,784,420,.85,.15]],
    declined_frozen:[[0,660,150,.85,.1],[170,660,350,.85,.1]],
    cancelled:[[0,1047,120,.55,.25],[110,784,220,.55,.15]],
    busy:[[0,466,110,.6,.2],[130,466,220,.6,.2]],
    cart_cleared:[[0,1568,110,.5,.3],[90,1175,110,.5,.25],[180,880,320,.55,.2]],
    item_removed:[[0,1760,90,.45,.3],[70,1319,220,.45,.25]],
    topup:[[0,1319,200,.7,.5],[90,1760,420,.8,.5]],
    withdraw:[[0,1760,200,.65,.4],[90,1319,380,.7,.35]],
    refund:[[0,1568,200,.6,.4],[120,1175,260,.65,.35],[240,1568,420,.7,.4]],
    account_created:[[0,1047,220,.7,.6],[110,1568,500,.8,.6]],
    freeze:[[0,1175,140,.6,.2],[120,880,300,.6,.15]],
    unfreeze:[[0,880,140,.6,.2],[120,1175,300,.65,.3]]
  };
  P.duplicate=P.unknown_card;P.declined_locked=P.declined_frozen;P.expired=P.cancelled;
  function note(c,out,t0,f,dur,amp,br){
    const g=c.createGain();g.connect(out);
    g.gain.setValueAtTime(0.0001,t0);
    g.gain.linearRampToValueAtTime(amp,t0+.008);
    g.gain.exponentialRampToValueAtTime(0.002,t0+dur);
    [[1,1],[2,.3*br],[3,.1*br],[1.004,.35],[2.76,.16*br]].forEach(([m,a])=>{
      if(a<=0)return;const o=c.createOscillator(),og=c.createGain();
      o.type='sine';o.frequency.value=f*m;og.gain.value=a/1.5;
      o.connect(og);og.connect(g);o.start(t0);o.stop(t0+dur+.05)});
  }
  function play(name,info){
    if(muted)return;let p=P[name];
    if(name==='item_added'){const f=2200+Math.min(+info||0,8)*60;p=[[0,f,70,.55,.7],[55,f*1.335,140,.55,.7]]}
    if(!p)return;const c=ensure();if(!c)return;
    const out=c.createGain();out.gain.value=.3;out.connect(c.destination);
    const dl=c.createDelay(.5),fb=c.createGain(),wet=c.createGain();     // soft echo
    dl.delayTime.value=.085;fb.gain.value=.28;wet.gain.value=.32;
    out.connect(dl);dl.connect(fb);fb.connect(dl);dl.connect(wet);wet.connect(c.destination);
    const t=c.currentTime+.02;
    p.forEach(([s,f,d,a,b])=>note(c,out,t+s/1000,f,d/1000,a,b));
  }
  document.addEventListener('pointerdown',()=>{if(!muted)ensure()},{passive:true});
  return{play,isMuted:()=>muted,toggle(){muted=!muted;try{localStorage.setItem('orbit_mute',muted?'1':'0')}catch(e){}if(!muted)play('known_card')}};
})();

const NAV=[['overview','Overview','home'],['register','Register','cart'],['terminal','Terminal','card'],['items','Items','tag'],['accounts','Accounts','users'],['transactions','Transactions','list'],['settings','Settings','sliders']];

/* ---------- api ---------- */
async function api(path,opt={}){
  const o={method:opt.method||'GET',headers:{},credentials:'same-origin'};
  if(opt.body!==undefined){o.method=opt.method||'POST';o.headers['Content-Type']='application/json';o.body=JSON.stringify(opt.body);}
  const r=await fetch(path,o); let j=null; try{j=await r.json()}catch(e){}
  if(r.status===401&&!path.startsWith('/api/login')){showLogin();throw new Error('Signed out');}
  if(!r.ok)throw new Error((j&&j.error)||('Error '+r.status));
  return j;
}
const act=async(fn,okMsg)=>{try{const r=await fn();if(okMsg)toast(okMsg,'ok');await tick();return r}catch(e){toast(e.message,'bad');return null}};

/* ---------- ui helpers ---------- */
function toast(msg,kind=''){
  const t=document.createElement('div');t.className='toast '+kind;
  t.innerHTML=(kind==='ok'?`<span class="ok">${ic('check')}</span>`:kind==='bad'?`<span class="bad">${ic('x')}</span>`:ic('bolt'))+`<span>${esc(msg)}</span>`;
  $('#toasts').appendChild(t);
  setTimeout(()=>{t.classList.add('out');setTimeout(()=>t.remove(),320)},3600);
}
let modals=[];
function openModal(html,onClose){
  const el=document.createElement('div');el.className='overlay';el.innerHTML=`<div class="modal">${html}</div>`;
  el._onClose=onClose;
  el.addEventListener('mousedown',e=>{if(e.target===el)closeModal()});
  el.addEventListener('click',e=>{if(e.target.closest('[data-x]'))closeModal()});
  document.body.appendChild(el);modals.push(el);return el.firstChild;
}
function closeModal(silent){
  const el=modals.pop();if(!el)return;el.remove();
  if(!silent&&el._onClose)el._onClose();
}
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&modals.length)closeModal()});
function ask({title,sub,fields=[],ok='Confirm',danger=false}){
  return new Promise(res=>{
    const m=openModal(`<h2>${title}</h2>${sub?`<p class="mut">${sub}</p>`:''}<form id="askf">${fields.map(f=>f.type==='check'
      ?`<label class="chk"><input type="checkbox" name="${f.id}" ${f.value?'checked':''}> ${f.label}</label>`
      :`<label class="fld"><span>${f.label}</span><input name="${f.id}" type="${f.type||'text'}" ${f.attrs||''} placeholder="${esc(f.placeholder||'')}" value="${esc(f.value??'')}" autocomplete="off"></label>`).join('')}
      <div class="mact"><button type="button" class="btn" data-x>Cancel</button><button class="btn ${danger?'danger':'primary'}">${ok}</button></div></form>`,()=>res(null));
    const f=$('#askf',m),first=f.querySelector('input:not([type=checkbox])');first&&setTimeout(()=>first.focus(),30);
    f.onsubmit=e=>{e.preventDefault();const o={};for(const x of fields){const i=f.elements[x.id];o[x.id]=x.type==='check'?i.checked:i.value}closeModal(true);res(o)};
  });
}
function ago(ts){
  const s=Math.max(0,Math.round(Date.now()/1000+skew-ts));
  if(s<5)return 'just now';if(s<60)return s+'s ago';if(s<3600)return Math.floor(s/60)+'m ago';
  if(s<86400)return Math.floor(s/3600)+'h ago';return new Date(ts*1000).toLocaleDateString([], {month:'short',day:'numeric'});
}
function countTo(el,to,fmt=money){
  if(!el)return;const from=+el.dataset.v||0;
  if(el.dataset.v===undefined){el.dataset.v=to;el.textContent=fmt(to);return}
  if(from===to)return;el.dataset.v=to;const t0=performance.now();
  (function f(t){const p=Math.min(1,(t-t0)/650),e=1-Math.pow(1-p,3);el.textContent=fmt(Math.round(from+(to-from)*e));if(p<1)requestAnimationFrame(f)})(t0);
}
const bankCard=a=>`<div class="bcard g${a.grad} ${a.status==='frozen'?'frozen':''}" data-acc="${a.id}">
 <div class="row"><div class="chip"></div><span class="cl">${ic('nfc')}</span></div>
 <div><div class="bal">${money(a.balance)}</div><div class="nm">${esc(a.name)}</div></div>
 <div class="row sm"><span>${a.uid_masked?esc(a.uid_masked):'NO CARD LINKED'}</span><span>${a.status==='frozen'?'FROZEN':a.has_pin?'PIN':''}</span></div></div>`;
const wavesSVG=()=>`<svg class="waves" viewBox="0 0 120 120" fill="none" stroke="url(#wg)" stroke-width="8" stroke-linecap="round"><path class="w1" d="M46 44a22 22 0 0 1 0 32"/><path class="w2" d="M62 30a42 42 0 0 1 0 60"/><path class="w3" d="M78 16a62 62 0 0 1 0 88"/></svg>`;
const barGlyph=i=>i.num?`<span class="numtag">${i.num}</span>`:(i.label?`<span class="mut">${esc(i.label)}</span>`:'<span class="mut">none</span>');

/* ---------- terminal preview ---------- */
function termScreen(v){
  const head=`<div class="ts-head"><span>${esc(v.merchant)}</span><span><i class="dot on"></i>online</span></div>`;
  const flash=v.flash?`<div class="ts-flash">${esc(v.flash.msg)}</div>`:'';
  if(v.mode==='charge')return head+`<div class="ts-body"><div class="ts-lab">TOTAL</div><div class="ts-amt">${money(v.amount)}</div><div class="ts-memo">${esc(v.memo)}</div>${wavesSVG()}<div class="ts-tap">Tap card to pay</div><div class="ts-bar"><i id="ts-fill"></i></div><div class="ts-cancel">Cancel</div></div>${flash}`;
  if(v.mode==='cart')return head+`<div class="ts-body" style="align-items:stretch"><div class="ts-lab" style="display:flex;justify-content:space-between;margin-bottom:6px"><span>CART</span><span>${v.count} item${v.count===1?'':'s'}</span></div>${v.lines.map(l=>`<div class="ts-row"><span>${l.q>1?l.q+'x ':''}${esc(l.n)}</span><b>${money(l.p)}</b></div>`).join('')}${v.more?`<div class="ts-memo">+${v.more} more</div>`:''}<div style="margin-top:auto;text-align:center"><div class="ts-lab">TOTAL</div><div class="ts-amt" style="font-size:40px">${money(v.cart_total)}</div></div><div style="display:flex;gap:8px;margin-top:10px"><div class="ts-cancel" style="margin:0;flex:1">Clear</div><div class="ts-cancel" style="margin:0;flex:2;background:linear-gradient(135deg,var(--acc),#5b8cff);border:0;color:#fff">Charge</div></div></div>`;
  if(v.mode==='pin')return head+`<div class="ts-body"><div class="ts-lab">${esc((v.holder||'').toUpperCase())}</div><div class="ts-amt" style="font-size:40px">${money(v.amount)}</div><div class="ts-memo">Enter your PIN</div><div class="ts-dots"><i></i><i></i><i></i><i></i></div><div class="ts-memo" style="color:#fda4af">${v.attempts_left<3?v.attempts_left+' tries left':''}</div><div class="ts-kp">${'123456789'.split('').map(n=>`<b>${n}</b>`).join('')}<b>&times;</b><b>0</b><b>&#10003;</b></div></div>${flash}`;
  if(v.mode==='result'){const r=v.result;return head+`<div class="ts-body"><div class="ts-circle ${r.ok?'ok':'no'}"><svg viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="3" stroke-linecap="round" stroke-linejoin="round">${r.ok?I.check:I.x}</svg></div><div class="ts-title">${esc(r.title)}</div><div class="ts-sub">${esc(r.sub)}</div><div class="ts-amt" style="font-size:36px;margin-top:20px">${money(r.amount)}</div>${r.ok&&r.balance!=null?`<div class="ts-sub">Remaining ${money(r.balance)}</div>`:''}</div>`}
  return head+`<div class="ts-body" style="justify-content:center">${wavesSVG()}<div class="ts-idle-t">Ready</div><div class="ts-sub">Waiting for a payment</div></div>`;
}
const termSig=v=>JSON.stringify([v.mode,v.amount,v.memo,v.flash&&v.flash.id,v.result&&v.result.id,v.attempts_left,v.holder,v.merchant,v.cart_total,v.count,v.lines]);
function termPreview(v,box){
  const sig=termSig(v);
  if(box._sig!==sig){box._sig=sig;box.innerHTML=termScreen(v)}
  const f=$('#ts-fill',box);if(f)f.style.width=Math.max(0,Math.min(100,(v.expires_in/(v.total||60))*100))+'%';
}

/* ---------- views ---------- */
const V={};

V.overview={
  mount(el){
    el.innerHTML=`<div class="kpis">
      <div class="panel kpi"><div class="lab">${ic('wallet')}Total balance held</div><div class="val" id="k-bal">$0.00</div></div>
      <div class="panel kpi"><div class="lab">${ic('bolt')}Volume today</div><div class="val" id="k-vol">$0.00</div></div>
      <div class="panel kpi"><div class="lab">${ic('card')}Payments today</div><div class="val" id="k-pay">0</div></div>
      <div class="panel kpi"><div class="lab">${ic('users')}Accounts</div><div class="val" id="k-acc">0</div></div></div>
    <div class="grid2">
      <div class="panel"><div class="ph"><h3>Payment volume &middot; 7 days</h3><span class="mut" id="chart-total"></span></div><div id="chart"></div></div>
      <div class="panel"><div class="ph"><h3>Live activity</h3><span class="pill"><i class="dot on"></i>live</span></div><div class="feed" id="feed"></div></div>
    </div>
    <div class="panel" style="margin-bottom:16px"><div class="ph"><h3>Cards</h3><button class="btn sm" data-go="accounts">Manage</button></div><div class="cards-row" id="ov-cards"></div></div>
    <div class="panel"><div class="ph"><h3>Recent transactions</h3><button class="btn sm" data-go="transactions">View all</button></div><div class="twrap"><table class="tbl"><tbody id="ov-tx"></tbody></table></div></div>`;
    this.sigs={};
  },
  update(){
    const st=S.stats;
    countTo($('#k-bal'),st.total_balance);countTo($('#k-vol'),st.volume_today);
    countTo($('#k-pay'),st.payments_today,n=>String(n));countTo($('#k-acc'),st.accounts,n=>String(n));
    const sg=JSON.stringify(st.volume_7d);
    if(this.sigs.c!==sg){this.sigs.c=sg;drawChart($('#chart'),st.volume_7d);
      const tot=st.volume_7d.reduce((a,d)=>a+d.cents,0);$('#chart-total').textContent=money(tot)+' total'}
    const fk={payment:'ok',declined:'bad',tap_unknown:'bad',tap:'',enroll:'cy',account:'mu',adjust:'warn',refund:'cy',charge:'',cancel:'mu',pin:'warn',item:'cy'};
    const fs=JSON.stringify(S.events.map(e=>[e.ts,e.text]));
    if(this.sigs.f!==fs){this.sigs.f=fs;
      $('#feed').innerHTML=S.events.length?S.events.map(e=>`<div class="fi"><span class="fd ${fk[e.kind]||''}"></span><span class="ft">${esc(e.text)}</span><span class="fa">${ago(e.ts)}</span></div>`).join(''):`<div class="empty">Nothing yet. Send a charge from the Terminal tab.</div>`}
    const cs=JSON.stringify(S.accounts.slice(0,6));
    if(this.sigs.a!==cs){this.sigs.a=cs;
      $('#ov-cards').innerHTML=S.accounts.slice(0,6).map(bankCard).join('')||`<div class="bcard add-card" data-go="accounts">${ic('plus')}Create your first account</div>`}
    const ts=JSON.stringify(S.recent.map(t=>t.id));
    if(this.sigs.t!==ts){this.sigs.t=ts;$('#ov-tx').innerHTML=txRows(S.recent,false)||`<tr><td class="empty">No transactions yet</td></tr>`}
  }
};
function drawChart(el,days){
  const W=560,H=210,pad=26,bw=44,max=Math.max(100,...days.map(d=>d.cents)),gap=(W-bw*7)/6;
  const bars=days.map((d,i)=>{const h=Math.max(d.cents?6:0,(d.cents/max)*(H-pad-24)),x=i*(bw+gap),y=H-pad-h;
    const lab=new Date(d.start*1000).toLocaleDateString([], {weekday:'short'});
    return `<g><title>${lab}: ${money(d.cents)} (${d.count} payments)</title><rect x="${x}" y="${H-pad-(H-pad-24)}" width="${bw}" height="${H-pad-24}" rx="10" fill="rgba(255,255,255,.04)"/><rect class="bar" x="${x}" y="${H-pad}" width="${bw}" height="0" rx="10" fill="url(#bg1)" data-y="${y}" data-h="${h}"/><text x="${x+bw/2}" y="${H-6}" fill="#8b95b5" font-size="12" font-weight="600" text-anchor="middle">${lab}</text>${d.cents?`<text x="${x+bw/2}" y="${y-7}" fill="#c4bcff" font-size="11.5" font-weight="700" text-anchor="middle">${money(d.cents).replace('.00','')}</text>`:''}</g>`}).join('');
  el.innerHTML=`<svg viewBox="0 0 ${W} ${H}">${bars}</svg>`;
  requestAnimationFrame(()=>requestAnimationFrame(()=>$$('.bar',el).forEach(b=>{b.setAttribute('y',b.dataset.y);b.setAttribute('height',b.dataset.h)})));
}
function txRows(list,withAction){
  return list.map(t=>`<tr><td class="mut">${ago(t.ts)}</td><td><b>${esc(t.account_name)}</b></td><td><span class="bdg b-${t.type}">${t.type}</span></td><td class="mut">${esc(t.memo)}</td><td class="r ${t.amount<0?'amt-neg':'amt-pos'}"><b>${t.amount>0?'+':''}${money(t.amount)}</b></td><td class="r mut">${money(t.balance_after)}</td>${withAction?`<td class="r">${t.type==='payment'&&!t.refunded?`<button class="btn sm" data-refund="${t.id}">${ic('undo')}Refund</button>`:t.refunded?'<span class="mut">refunded</span>':''}</td>`:''}</tr>`).join('');
}

/* ---- camera scanner: reads a handwritten number (OCR in the browser) + real barcodes / QR ---- */
let cam=null,ocr=null;
function stopCamera(){
  if(cam){cam.stop=true;cam.stream&&cam.stream.getTracks().forEach(t=>t.stop());cam=null}
  const b=$('#cam-box');if(b)b.hidden=true;
  const bt=$('#cam-btn');if(bt)bt.innerHTML=ic('cam')+'Camera';
}
async function getOcr(){
  if(ocr)return ocr;
  if(!window.Tesseract){
    await new Promise((res,rej)=>{const sc=document.createElement('script');
      sc.src='https://cdn.jsdelivr.net/npm/tesseract.js@5/dist/tesseract.min.js';sc.onload=res;sc.onerror=()=>rej(new Error('ocr'));document.head.appendChild(sc)});
  }
  const w=await Tesseract.createWorker('eng');
  await w.setParameters({tessedit_char_whitelist:'0123456789',tessedit_pageseg_mode:'7'});
  ocr=w;return w;
}
/* black-and-white the picture (Otsu threshold) so pen on paper stands out; false = no ink in view */
function binarize(cv,ctx){
  const im=ctx.getImageData(0,0,cv.width,cv.height),d=im.data,n=d.length/4,g=new Uint8Array(n),hist=new Array(256).fill(0);
  let lo=255,hi=0;
  for(let i=0,j=0;i<d.length;i+=4,j++){const y=Math.round(d[i]*.3+d[i+1]*.59+d[i+2]*.11);g[j]=y;hist[y]++;if(y<lo)lo=y;if(y>hi)hi=y}
  if(hi-lo<50)return false;
  let sum=0;for(let t=0;t<256;t++)sum+=t*hist[t];
  let sb=0,wb=0,best=0,th=128;
  for(let t=0;t<256;t++){wb+=hist[t];if(!wb)continue;const wf=n-wb;if(!wf)break;sb+=t*hist[t];
    const mb=sb/wb,mf=(sum-sb)/wf,v=wb*wf*(mb-mf)*(mb-mf);if(v>best){best=v;th=t}}
  for(let i=0,j=0;i<d.length;i+=4,j++){const c=g[j]>th?255:0;d[i]=d[i+1]=d[i+2]=c;d[i+3]=255}
  ctx.putImageData(im,0,0);return true;
}
async function runCamera(c){
  const v=c.video,cv=document.createElement('canvas'),ctx=cv.getContext('2d',{willReadFrequently:true});
  const det=('BarcodeDetector' in window)?new BarcodeDetector():null;
  const lab=$('#cam-num');
  let w=null;
  if(lab)lab.textContent='loading reader\u2026';
  try{w=await getOcr()}catch(e){toast('Could not load the number reader (it needs internet). Barcodes still work.','bad')}
  let last=0,streak=0,held='',seen=Date.now();
  const hit=code=>{seen=Date.now();if(code===held)return;held=code;
    const bd=$('.camband');if(bd){bd.classList.add('hit');setTimeout(()=>bd.classList.remove('hit'),250)}
    scanCode(code)};
  while(!c.stop){
    if(v.videoWidth){
      let real='';
      if(det){try{const r=await det.detect(v);if(r.length)real=String(r[0].rawValue||'').replace(/[^0-9A-Za-z._-]/g,'').toUpperCase()}catch(e){}}
      if(real.length>=3){hit(real);if(lab)lab.textContent=real;streak=0}
      else if(w){
        const sw=v.videoWidth,sh=v.videoHeight,y0=Math.floor(sh*.3),hh=Math.floor(sh*.4),sc=Math.min(1,700/sw);
        cv.width=Math.round(sw*sc);cv.height=Math.round(hh*sc);
        ctx.drawImage(v,0,y0,sw,hh,0,0,cv.width,cv.height);
        let num=0;
        if(binarize(cv,ctx)){
          try{const r=await w.recognize(cv),t=(r.data.text||'').replace(/\D/g,'');
            if(t.length>=1&&t.length<=3&&r.data.confidence>=40){const n=parseInt(t,10);if(n>=1&&n<=MAXN)num=n}}catch(e){}
        }
        if(num){
          if(num===last)streak++;else{last=num;streak=1}
          seen=Date.now();
          if(lab)lab.textContent='#'+num+(streak>=2?' \u2713':'\u2026');
          if(streak>=2)hit('NUM'+String(num).padStart(3,'0'));
        }else{last=0;streak=0;if(lab&&Date.now()-seen>600)lab.textContent='looking\u2026'}
      }
      if(held&&Date.now()-seen>1200)held='';          // paper went away: the next one counts again
    }
    await new Promise(r=>setTimeout(r,60));
  }
}
async function toggleCamera(){
  if(cam){stopCamera();return}
  if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){toast('Camera needs a secure (https) page','bad');return}
  try{
    const stream=await navigator.mediaDevices.getUserMedia({video:{facingMode:'environment',width:{ideal:1280}},audio:false});
    const video=$('#cam-v');video.srcObject=stream;await video.play();
    cam={stream,video,stop:false};
    $('#cam-box').hidden=false;$('#cam-btn').innerHTML=ic('x')+'Stop camera';
    runCamera(cam);
  }catch(e){toast('Camera not available. Allow camera access and try again.','bad')}
}

/* ---- register (items + cart + scanning) ---- */
async function scanCode(code){
  try{const r=await api('/api/scan',{body:{code}});
    toast(r.result==='item'?`Added ${r.name}`:r.result==='item_linked'?`Code linked to ${r.name}`:'Done','ok');
  }catch(e){toast(e.message,'bad')}
  tick();
}
async function cartAdd(id,delta){try{await api('/api/cart/add',{body:{item_id:id,delta}})}catch(e){toast(e.message,'bad')}tick()}
V.register={
  mount(el){
    el.innerHTML=`<div class="tgrid"><div>
      <div class="toolbar"><div class="search">${ic('nfc')}<input id="scan-in" placeholder="Type or scan a code, then Enter" autocomplete="off" autocapitalize="off"></div><button class="btn primary" id="cam-btn">${ic('cam')}Camera</button></div>
      <div class="cambox" id="cam-box" hidden><video id="cam-v" playsinline muted></video><div class="camband"></div><div class="camnum" id="cam-num">looking&hellip;</div><div class="camtip">Hold the paper so the number is inside the box</div></div>
      <div class="igrid" id="reg-grid"></div></div>
      <div class="panel pos" id="cart-panel"></div></div>`;
    this.sg='';this.sc='';this.lastTotal=null;
    const si=$('#scan-in');
    si.onkeydown=e=>{if(e.key!=='Enter')return;const code=si.value.trim();si.value='';if(code)scanCode(code)};
    $('#cam-btn').onclick=toggleCamera;
    $('#reg-grid').onclick=e=>{const t=e.target.closest('[data-add]');if(t)cartAdd(+t.dataset.add,1)};
    $('#cart-panel').onclick=async e=>{
      const q=e.target.closest('[data-q]');if(q){const [id,d]=q.dataset.q.split(':');cartAdd(+id,+d);return}
      if(e.target.closest('[data-clr]')){await act(()=>api('/api/cart/clear',{body:{}}));return}
      if(e.target.closest('[data-chk]')){await act(()=>api('/api/cart/checkout',{body:{}}),'Sent to terminal')}
    };
    if(!matchMedia('(pointer:coarse)').matches)si.focus();
  },
  update(){
    const gs=JSON.stringify(S.items);
    if(gs!==this.sg){this.sg=gs;
      $('#reg-grid').innerHTML=S.items.map(i=>`<button class="tile" data-add="${i.id}"><b>${esc(i.name)}</b><span><span class="pr">${money(i.price)}</span><div class="tg">${i.label?esc(i.label):'no code yet'}</div></span></button>`).join('')||`<div class="empty" style="grid-column:1/-1">No items yet. Add some in the Items tab.</div>`}
    const c=S.charge,cj=S.cart;
    const active=c&&(c.status==='pending'||c.status==='need_pin');
    const recent=c&&c.finished_at&&(S.server_time-c.finished_at<8)&&['approved','declined'].includes(c.status);
    const cs=JSON.stringify([cj,active&&[c.id,c.status,c.expires_in],recent&&[c.id,c.status]]);
    if(cs===this.sc)return;this.sc=cs;
    let h=`<div class="ph"><h3>Cart</h3><span class="mut">${cj.count} item${cj.count===1?'':'s'}</span></div>`;
    if(recent&&!active)h+=`<div style="margin-bottom:10px"><span class="status-chip ${c.status==='approved'?'sc-ok':'sc-bad'}">${ic(c.status==='approved'?'check':'x')}${c.status==='approved'?'Paid &middot; '+esc(c.holder||''):'Declined &middot; '+esc(c.reason||'')}</span></div>`;
    h+=cj.lines.map(l=>`<div class="cart-line"><div class="cn">${esc(l.name)}<div class="mut" style="font-size:12px;font-weight:500">${money(l.price)} each</div></div>${active?`<span class="mut">&times;${l.qty}</span>`:`<span class="qty"><button data-q="${l.item_id}:-1">&minus;</button>${l.qty}<button data-q="${l.item_id}:1">+</button></span>`}<span class="cp">${money(l.total)}</span></div>`).join('')||`<div class="empty">Press Camera and hold up a paper with a number,<br>or tap an item on the left.</div>`;
    h+=`<div class="cart-total"><span class="mut">Total</span><span id="cart-sum">${money(cj.total)}</span></div>`;
    if(active)h+=`<div style="text-align:center"><span class="status-chip sc-wait"><i class="spin"></i>${c.status==='need_pin'?esc(c.holder||'Customer')+' is entering PIN':'Waiting for card &middot; '+c.expires_in+'s'}</span><div style="margin-top:12px"><button class="btn danger" data-cancel="${c.id}">Cancel charge</button></div></div>`;
    else h+=`<div class="cart-act"><button class="btn" data-clr ${cj.count?'':'disabled'}>Clear</button><button class="btn primary" data-chk ${cj.count?'':'disabled'}>${ic('nfc')}Charge ${money(cj.total)}</button></div>`;
    $('#cart-panel').innerHTML=h;
    if(this.lastTotal!==null&&this.lastTotal!==cj.total){const s=$('#cart-sum');s&&s.classList.add('bump')}
    this.lastTotal=cj.total;
  }
};

/* ---- items ---- */
async function newItem(){
  const r=await ask({title:'New item',sub:'Give it a name and price. It gets a number: just write that number on a piece of paper. Neat is optional.',ok:'Create item',fields:[
    {id:'name',label:'Name',placeholder:'e.g. Iced coffee',attrs:'maxlength="40"'},
    {id:'price',label:'Price ($)',type:'number',attrs:'step="0.01" min="0.01"',placeholder:'0.00'},
    {id:'num',label:'Number to write (1-'+MAXN+', leave empty for the next free one)',type:'number',attrs:'min="1" max="'+MAXN+'" step="1"',placeholder:'auto'},
    {id:'code',label:'Real barcode instead (optional)',attrs:'maxlength="40"'}]});
  if(!r)return;
  const res=await act(()=>api('/api/items',{body:r}));
  if(res){toast(res.num?`${r.name}: write the number ${res.num}`:'Item created','ok')}
}
async function itemClick(e){
  const b=e.target.closest('[data-i]');if(!b)return;e.preventDefault();
  const k=b.dataset.i,id=+b.dataset.id,cur=S.items.find(x=>x.id===id);
  if(!cur)return;
  if(k==='edit'){
    const r=await ask({title:'Edit item',ok:'Save',fields:[{id:'name',label:'Name',value:cur.name,attrs:'maxlength="40"'},{id:'price',label:'Price ($)',type:'number',value:(cur.price/100).toFixed(2),attrs:'step="0.01" min="0.01"'},{id:'num',label:'Number to write (1-'+MAXN+')',type:'number',value:cur.num||'',attrs:'min="1" max="'+MAXN+'" step="1"'},{id:'code',label:'Real barcode instead (optional)',value:cur.num?'':(cur.code||''),attrs:'maxlength="40"'}]});
    if(r)await act(()=>api('/api/items/'+id,{method:'PATCH',body:r}),'Item saved');
  }else if(k==='del'){
    const r=await ask({title:'Delete item?',sub:esc(cur.name)+' will be removed from the register.',ok:'Delete',danger:true});
    if(r)await act(()=>api('/api/items/'+id,{method:'DELETE'}),'Item deleted');
  }
}
V.items={
  q:'',
  mount(el){
    el.innerHTML=`<div class="toolbar"><div class="search">${ic('search')}<input id="it-q" placeholder="Search items" value="${esc(this.q)}"></div><div class="sp"></div><button class="btn primary" id="it-new">${ic('plus')}New item</button></div>
    <div class="info-box">No NFC or barcode needed. <b>Write the item's number</b> on a piece of paper in big, dark digits (a thick pen works best), then hold it up to the camera in the Register tab. Keep it on a plain light background and write the digits a little apart.</div>
    <div class="panel"><div class="twrap"><table class="tbl"><thead><tr><th>Item</th><th class="r">Price</th><th>Write this</th><th class="r">Sold</th><th></th></tr></thead><tbody id="it-body"></tbody></table></div></div>`;
    $('#it-q').oninput=e=>{this.q=e.target.value;this.sig='';this.update()};
    $('#it-new').onclick=newItem;
    el.onclick=itemClick;this.sig='';
  },
  update(){
    const list=S.items.filter(i=>i.name.toLowerCase().includes(this.q.toLowerCase()));
    const sg=JSON.stringify(list);if(sg===this.sig)return;this.sig=sg;
    $('#it-body').innerHTML=list.map(i=>`<tr><td><b>${esc(i.name)}</b></td><td class="r">${money(i.price)}</td><td>${barGlyph(i)}</td><td class="r mut">${i.sold}</td><td class="r"><button class="btn sm" data-i="edit" data-id="${i.id}">Edit</button> <button class="btn sm danger" data-i="del" data-id="${i.id}" aria-label="Delete">${ic('trash')}</button></td></tr>`).join('')||`<tr><td colspan="5" class="empty">No items yet. Create one and write its number.</td></tr>`;
  }
};

/* ---- terminal ---- */
let amt=0, memoText='', dismissed=null;
V.terminal={
  mount(el){
    el.innerHTML=`<div class="tgrid">
      <div class="panel pos" id="pos">
        <div class="ph"><h3>New charge</h3><span class="mut" id="lasttap"></span></div>
        <div class="pos-amt zero" id="pos-amt">$0.00</div>
        <div class="chips">${[100,500,1000,2000].map(c=>`<button data-set="${c}">${money(c).replace('.00','')}</button>`).join('')}</div>
        <input class="memo" id="pos-memo" maxlength="40" placeholder="What's it for? (optional)">
        <div class="keypad">${'123456789'.split('').map(n=>`<button data-k="${n}">${n}</button>`).join('')}<button data-k="00">00</button><button data-k="0">0</button><button data-k="del" aria-label="Delete">&#9003;</button></div>
        <button class="btn primary big" id="pos-send" disabled>${ic('nfc')}Send to terminal</button>
        <div class="lock" id="pos-lock" hidden></div>
      </div>
      <div><div class="device"><div class="dwrap"><div class="dscreen" id="dscreen"></div></div></div><div class="dcap" id="dcap">Live mirror of the terminal screen</div></div></div>`;
    $('#pos-memo').value=memoText;$('#pos-memo').oninput=e=>memoText=e.target.value;
    this.draw();
  },
  draw(){const a=$('#pos-amt');a.textContent=money(amt);a.classList.toggle('zero',!amt);$('#pos-send').disabled=!amt},
  update(){
    const c=S.charge,t=S.terminal,lock=$('#pos-lock');
    termPreview(t,$('#dscreen'));
    const lt=S.last_tap;$('#lasttap').textContent=lt?`Last tap: ${lt.name||lt.uid_masked} \u00b7 ${ago(lt.ts)}`:'';
    const dev=S.devices.find(d=>d.role==='terminal');
    $('#dcap').innerHTML=dev&&dev.online?'Live mirror of the terminal screen':'<span class="bad">Terminal screen is offline</span> &middot; this is a preview';
    const active=c&&(c.status==='pending'||c.status==='need_pin');
    const recent=c&&c.finished_at&&(S.server_time-c.finished_at<12)&&dismissed!==c.id;
    if(!active&&!recent){lock.hidden=true;return}
    lock.hidden=false;
    let chip='',btn='';
    if(active){
      chip=`<span class="status-chip sc-wait"><i class="spin"></i>${c.status==='need_pin'?esc(c.holder||'Customer')+' is entering PIN':'Waiting for card &middot; '+c.expires_in+'s'}</span>`;
      btn=`<button class="btn danger" data-cancel="${c.id}">Cancel charge</button>`;
    }else{
      const ok=c.status==='approved';
      chip=`<span class="status-chip ${ok?'sc-ok':'sc-bad'}">${ic(ok?'check':'x')}${ok?'Approved &middot; '+esc(c.holder||''):c.status==='declined'?'Declined &middot; '+esc(c.reason||''):c.status==='expired'?'Timed out':'Cancelled'}</span>`;
      btn=`<button class="btn primary" data-dismiss="${c.id}">New charge</button>`;
    }
    const sig=JSON.stringify([c.id,c.status,c.expires_in]);
    if(lock._sig!==sig){lock._sig=sig;lock.innerHTML=`<div class="mut">${esc(c.memo||'Charge')}</div><div class="big-amt">${money(c.amount)}</div>${chip}<div style="margin-top:10px">${btn}</div>`}
  }
};

/* ---- accounts ---- */
V.accounts={
  q:'',
  mount(el){
    el.innerHTML=`<div class="toolbar"><div class="search">${ic('search')}<input id="acc-q" placeholder="Search accounts" value="${esc(this.q)}"></div><div class="sp"></div><button class="btn primary" id="new-acc">${ic('plus')}New account</button></div><div class="cards-row" id="acc-grid"></div>`;
    $('#acc-q').oninput=e=>{this.q=e.target.value;this.sig='';this.update()};
    $('#new-acc').onclick=newAccount;this.sig='';
  },
  update(){
    const list=S.accounts.filter(a=>a.name.toLowerCase().includes(this.q.toLowerCase()));
    const sg=JSON.stringify(list);
    if(sg===this.sig)return;this.sig=sg;
    $('#acc-grid').innerHTML=list.map(bankCard).join('')+`<div class="bcard add-card" id="add-card">${ic('plus')}New account</div>`;
    $('#add-card').onclick=newAccount;
  }
};
async function newAccount(){
  const r=await ask({title:'New account',sub:'Create a wallet, then link an NFC card to it.',ok:'Create account',fields:[
    {id:'name',label:'Name',placeholder:'e.g. Ada Lovelace'},
    {id:'balance',label:'Starting balance ($)',type:'number',attrs:'step="0.01" min="0"',placeholder:'0.00'},
    {id:'pin',label:'4-digit PIN (optional)',type:'password',attrs:'inputmode="numeric" maxlength="4" pattern="\\d{4}"',placeholder:'\u2022\u2022\u2022\u2022'},
    {id:'enroll',type:'check',label:'Link a card right now',value:true}]});
  if(!r)return;
  const res=await act(()=>api('/api/accounts',{body:{name:r.name,balance:r.balance,pin:r.pin,enroll:r.enroll}}),'Account created');
  if(res&&r.enroll)openAccount(res.id);
}
let openAcc=null;
function accModalHTML(a){
  const en=S.enroll&&S.enroll.account_id===a.id;
  return `<div style="max-width:340px;margin:0 auto 18px">${bankCard(a)}</div>
  ${en?`<div class="enroll-box"><div class="ring"></div><div><b>Tap the card on the reader</b><div class="mut" style="font-size:13px">Waiting&hellip; ${S.enroll.expires_in}s &middot; <a href="#" data-enroll-cancel style="color:var(--acc2)">cancel</a></div></div></div>`:''}
  <div class="mrow"><button class="btn primary" data-a="topup">${ic('up')}Add money</button><button class="btn" data-a="withdraw">${ic('down')}Withdraw</button>
  <button class="btn" data-a="link">${ic('nfc')}${a.uid?'Replace card':'Link card'}</button><button class="btn" data-a="pin">${ic('lock')}${a.has_pin?'Change PIN':'Set PIN'}</button>
  <button class="btn" data-a="freeze">${ic(a.status==='frozen'?'play':'pause')}${a.status==='frozen'?'Unfreeze':'Freeze'}</button><button class="btn" data-a="rename">Rename</button></div>
  <div class="ph" style="margin-top:6px"><h3>Recent activity</h3>${a.uid?`<button class="btn sm" data-a="unlink">Unlink card</button>`:''}</div>
  <div class="twrap"><table class="tbl" style="min-width:0"><tbody id="acc-tx"></tbody></table></div>
  <div class="mact" style="margin-top:16px"><button class="btn danger sm" data-a="delete">${ic('trash')}Close account</button><button class="btn" data-x>Done</button></div>`;
}
async function openAccount(id){
  const a=S.accounts.find(x=>x.id===id);if(!a)return;
  openAcc={id,sig:''};
  const m=openModal(`<h2>${esc(a.name)}</h2><div id="accbody"></div>`,()=>{openAcc=null});
  m.onclick=async e=>{
    const b=e.target.closest('[data-a]');
    if(e.target.closest('[data-enroll-cancel]')){e.preventDefault();await act(()=>api('/api/enroll',{method:'DELETE'}));return}
    if(!b)return;const k=b.dataset.a,cur=S.accounts.find(x=>x.id===id);if(!cur)return;
    if(k==='topup'||k==='withdraw'){
      const r=await ask({title:k==='topup'?'Add money':'Withdraw',sub:esc(cur.name)+' \u00b7 balance '+money(cur.balance),ok:k==='topup'?'Add':'Withdraw',fields:[{id:'amount',label:'Amount ($)',type:'number',attrs:'step="0.01" min="0.01"',placeholder:'0.00'},{id:'memo',label:'Note (optional)',attrs:'maxlength="60"'}]});
      if(r)await act(()=>api(`/api/accounts/${id}/adjust`,{body:{kind:k,amount:r.amount,memo:r.memo}}),k==='topup'?'Money added':'Withdrawn');
    }else if(k==='link'){await act(()=>api('/api/enroll',{body:{account_id:id}}))}
    else if(k==='pin'){
      const r=await ask({title:cur.has_pin?'Change PIN':'Set PIN',sub:'Customers enter this on the terminal. Leave empty to remove the PIN.',ok:'Save PIN',fields:[{id:'pin',label:'4-digit PIN',type:'password',attrs:'inputmode="numeric" maxlength="4"',placeholder:'\u2022\u2022\u2022\u2022'}]});
      if(r)await act(()=>api('/api/accounts/'+id,{method:'PATCH',body:{pin:r.pin}}),r.pin?'PIN saved':'PIN removed');
    }else if(k==='freeze'){await act(()=>api('/api/accounts/'+id,{method:'PATCH',body:{status:cur.status==='frozen'?'active':'frozen'}}),cur.status==='frozen'?'Card unfrozen':'Card frozen')}
    else if(k==='rename'){const r=await ask({title:'Rename',ok:'Save',fields:[{id:'name',label:'Name',value:cur.name,attrs:'maxlength="40"'}]});if(r)await act(()=>api('/api/accounts/'+id,{method:'PATCH',body:{name:r.name}}),'Renamed')}
    else if(k==='unlink'){await act(()=>api(`/api/accounts/${id}/unlink`,{method:'POST',body:{}}),'Card unlinked')}
    else if(k==='delete'){const r=await ask({title:'Close this account?',sub:`${esc(cur.name)} will be removed. Past transactions stay in the ledger.`,ok:'Close account',danger:true});
      if(r){const ok=await act(()=>api('/api/accounts/'+id,{method:'DELETE'}),'Account closed');if(ok)closeModal()}}
  };
  refreshAccModal();
}
async function refreshAccModal(){
  if(!openAcc)return;const a=S.accounts.find(x=>x.id===openAcc.id);
  if(!a){return}
  const sg=JSON.stringify([a,S.enroll&&S.enroll.expires_in,S.last_txn_id]);
  if(openAcc.sig===sg)return;
  const prevUid=openAcc.uid;openAcc.sig=sg;
  if(prevUid===null&&a.uid)toast('Card linked to '+a.name,'ok');openAcc.uid=a.uid||null;
  const body=$('#accbody');if(!body)return;body.innerHTML=accModalHTML(a);
  try{const tx=await api('/api/transactions?limit=6&account_id='+a.id);const t=$('#acc-tx');
    if(t)t.innerHTML=tx.length?tx.map(x=>`<tr><td class="mut">${ago(x.ts)}</td><td><span class="bdg b-${x.type}">${x.type}</span></td><td class="r ${x.amount<0?'amt-neg':'amt-pos'}"><b>${x.amount>0?'+':''}${money(x.amount)}</b></td></tr>`).join(''):`<tr><td class="empty">No activity yet</td></tr>`}catch(e){}
}

/* ---- transactions ---- */
V.transactions={
  type:'',q:'',
  mount(el){
    el.innerHTML=`<div class="toolbar"><div class="search">${ic('search')}<input id="tx-q" placeholder="Search name or note" value="${esc(this.q)}"></div>
      <div class="seg" id="tx-seg">${[['','All'],['payment','Payments'],['topup','Top-ups'],['withdrawal','Withdrawals'],['refund','Refunds']].map(([v,l])=>`<button data-t="${v}" class="${this.type===v?'on':''}">${l}</button>`).join('')}</div>
      <div class="sp"></div><a class="btn" href="/api/transactions.csv" download>${ic('dl')}Export CSV</a></div>
      <div class="panel"><div class="twrap"><table class="tbl"><thead><tr><th>Time</th><th>Account</th><th>Type</th><th>Note</th><th class="r">Amount</th><th class="r">Balance</th><th></th></tr></thead><tbody id="tx-body"></tbody></table></div></div>`;
    let tm;$('#tx-q').oninput=e=>{this.q=e.target.value;clearTimeout(tm);tm=setTimeout(()=>this.load(),250)};
    $('#tx-seg').onclick=e=>{const b=e.target.closest('[data-t]');if(!b)return;this.type=b.dataset.t;$$('#tx-seg button').forEach(x=>x.classList.toggle('on',x===b));this.load()};
    this.last=-1;this.load();
  },
  async load(){
    try{const l=await api(`/api/transactions?limit=300&type=${encodeURIComponent(this.type)}&q=${encodeURIComponent(this.q)}`);
      const b=$('#tx-body');if(b)b.innerHTML=txRows(l,true)||`<tr><td colspan="7" class="empty">No transactions match</td></tr>`}catch(e){}
  },
  update(){if(S.last_txn_id!==this.last){this.last=S.last_txn_id;this.load()}}
};

/* ---- settings ---- */
V.settings={
  async mount(el){
    el.innerHTML='<div class="empty">Loading&hellip;</div>';
    let s;try{s=await api('/api/settings')}catch(e){return}
    if(view!=='settings')return;
    const cfg=`const char* SERVER_HOST = "${s.server_host}";\nconst char* DEVICE_KEY  = "${s.device_key}";`;
    el.innerHTML=`${s.warnings.map(w=>`<div class="warn-box">&#9888; ${esc(w)}</div>`).join('')}
    <div class="grid2"><div class="panel"><div class="ph"><h3>Terminal</h3></div>
      <label class="fld"><span>Merchant name (shown on the terminal)</span><input id="s-m" maxlength="24" value="${esc(s.merchant)}"></label>
      <label class="fld"><span>Charge timeout: <b id="s-tv">${s.timeout}</b> seconds</span><input id="s-t" type="range" min="15" max="180" step="5" value="${s.timeout}"></label>
      <button class="btn primary" id="s-save">Save settings</button></div>
    <div class="panel"><div class="ph"><h3>Connect your ESP32s</h3><button class="btn sm" id="s-copy">${ic('copy')}Copy</button></div>
      <p class="mut" style="font-size:14px;margin-bottom:12px">Paste these two lines into both sketches (reader and terminal), plus your Wi-Fi name and password.</p>
      <pre class="code" id="s-cfg">${esc(cfg)}</pre></div></div>`;
    $('#s-t').oninput=e=>$('#s-tv').textContent=e.target.value;
    $('#s-save').onclick=()=>act(()=>api('/api/settings',{body:{merchant:$('#s-m').value,timeout:+$('#s-t').value}}),'Settings saved');
    $('#s-copy').onclick=()=>{navigator.clipboard&&navigator.clipboard.writeText(cfg).then(()=>toast('Copied','ok'))};
  },
  update(){}
};

/* ---------- core ---------- */
function drawPills(){
  const mk=(role,label)=>{const d=S.devices.find(x=>x.role===role);const on=d&&d.online;
    const extra=on&&d.info&&d.info.rssi?` &middot; ${esc(d.info.rssi)} dBm`:'';
    return `<span class="pill"><i class="dot ${on?'on':'off'}"></i>${label} ${on?'online'+extra:d?'offline':'not seen'}</span>`};
  $('#pills').innerHTML=mk('reader','Reader')+mk('terminal','Terminal')+`<button class="pill" data-snd title="Dashboard sounds">${SND.isMuted()?'\u{1F507} Sound off':'\u{1F50A} Sound on'}</button>`;
}
function handleState(s){
  skew=s.server_time-Date.now()/1000;
  if(Array.isArray(s.cues)){if(lastCue>=0)s.cues.slice(-3).forEach(c=>SND.play(c.name,c.info));if(s.cue_last>=0)lastCue=s.cue_last}
  const c=s.charge;
  if(prevCharge&&c&&prevCharge.id===c.id&&['pending','need_pin'].includes(prevCharge.status)&&c.status!==prevCharge.status){
    if(c.status==='approved')toast(`${c.holder||'Customer'} paid ${money(c.amount)}`,'ok');
    else if(c.status==='declined')toast(`Declined: ${c.reason||''}`,'bad');
  }
  prevCharge=c;
  const ie=s.item_enroll;
  if(prevIE&&!ie){const it=s.items.find(i=>i.id===prevIE.id);if(it&&it.code&&it.code!==prevIE.code)toast('Tag linked to '+it.name,'ok')}
  prevIE=ie?{id:ie.item_id,code:(s.items.find(i=>i.id===ie.item_id)||{}).code}:null;
  S=s;drawPills();
  const v=V[view];v&&v.update&&v.update();refreshAccModal();
}
let busy=false;
async function tick(){
  if(!authed||busy)return;busy=true;
  try{handleState(await api('/api/state?tz='+new Date().getTimezoneOffset()+'&cue='+lastCue))}catch(e){}finally{busy=false}
}
function route(){
  stopCamera();
  const h=(location.hash||'#/overview').replace('#/','');view=V[h]?h:'overview';
  $$('#nav button,#tabbar button').forEach(b=>b.classList.toggle('on',b.dataset.go===view));
  $('#title').textContent=NAV.find(n=>n[0]===view)[1];
  const el=$('#view');el.style.animation='none';el.offsetHeight;el.style.animation='';el.onclick=null;
  V[view].mount(el);if(S&&V[view].update)V[view].update();
}
function showLogin(){stopCamera();authed=false;S=null;lastCue=-1;$('#app').hidden=true;$('#login').hidden=false;modals.splice(0).forEach(m=>m.remove());setTimeout(()=>$('#lpw').focus(),50)}
async function showApp(){
  authed=true;$('#login').hidden=true;$('#app').hidden=false;
  $('#nav').innerHTML=NAV.map(([k,l,i])=>`<button data-go="${k}">${ic(i)}${l}</button>`).join('');
  $('#tabbar').innerHTML=NAV.map(([k,l,i])=>`<button data-go="${k}">${ic(i)}${l}</button>`).join('');
  $('#logout').innerHTML=ic('out')+'Sign out';
  $('#srvtxt').textContent=location.host;
  await tick();route();
}
document.addEventListener('click',async e=>{
  if(e.target.closest('[data-snd]')){SND.toggle();drawPills();return}
  const g=e.target.closest('[data-go]');if(g){location.hash='#/'+g.dataset.go;return}
  const ac=e.target.closest('[data-acc]');if(ac&&!e.target.closest('.overlay')){openAccount(+ac.dataset.acc);return}
  const rf=e.target.closest('[data-refund]');
  if(rf){const r=await ask({title:'Refund this payment?',sub:'The money goes back to the customer\u2019s balance.',ok:'Refund',danger:true});if(r){await act(()=>api(`/api/transactions/${rf.dataset.refund}/refund`,{method:'POST',body:{}}),'Refunded');V.transactions.load&&view==='transactions'&&V.transactions.load()}return}
  const k=e.target.closest('[data-k]');
  if(k&&view==='terminal'){const v=k.dataset.k;if(v==='del')amt=Math.floor(amt/10);else if(v==='00')amt=Math.min(amt*100,9999999);else amt=Math.min(amt*10+(+v),9999999);V.terminal.draw();return}
  const st=e.target.closest('[data-set]');if(st&&view==='terminal'){amt=+st.dataset.set;V.terminal.draw();return}
  const cn=e.target.closest('[data-cancel]');if(cn){await act(()=>api(`/api/charges/${cn.dataset.cancel}/cancel`,{method:'POST',body:{}}),'Charge cancelled');return}
  const dm=e.target.closest('[data-dismiss]');if(dm){dismissed=dm.dataset.dismiss;amt=0;memoText='';$('#pos-memo').value='';V.terminal.draw();V.terminal.update();return}
  if(e.target.closest('#pos-send')){
    const r=await act(()=>api('/api/charges',{body:{amount:amt/100,memo:memoText}}),'Sent to terminal');
    if(r)dismissed=null;return}
});
$('#logout').onclick=async()=>{await api('/api/logout',{method:'POST',body:{}}).catch(()=>{});showLogin()};
$('#lform').onsubmit=async e=>{
  e.preventDefault();$('#lerr').textContent='';
  try{await api('/api/login',{body:{password:$('#lpw').value}});$('#lpw').value='';showApp()}
  catch(err){$('#lerr').textContent=err.message}
};
window.addEventListener('hashchange',()=>authed&&route());
setInterval(()=>{if(!document.hidden)tick()},1000);
document.addEventListener('visibilitychange',()=>{if(!document.hidden)tick()});
(async()=>{try{const s=await api('/api/session');s.authed?showApp():showLogin()}catch(e){showLogin()}})();
})();
</script>
</body>
</html>
"""

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5000, debug=True)
