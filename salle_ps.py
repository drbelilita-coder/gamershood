#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Salle PlayStation - serveur local
- Garde les chronos et l'historique dans salle_data.json (à côté de ce fichier)
- Détecte le jeu en cours sur les PS4 / PS4 Pro (réseau local, sans compte PSN) :
  le chrono démarre quand un jeu est lancé et se met en pause quand le jeu est quitté
- Pilote les prises connectées Shelly (allumer / couper l'écran des postes)
- Sert l'application sur http://<IP-du-PC>:8080 (ouvrable depuis le téléphone sur le même Wi-Fi)
Aucune installation supplémentaire : Python 3.8+ suffit.
"""
import json, os, re, threading, time, socket, math, hashlib, platform, sys, collections, secrets, ipaddress, uuid, hmac
import urllib.request, urllib.error
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from concurrent.futures import ThreadPoolExecutor

FROZEN = bool(getattr(sys, 'frozen', False))   # version .exe (Gamershood.exe)
if FROZEN:
    # le programme est dans %LOCALAPPDATA%\SallePS\app, les données restent dans %LOCALAPPDATA%\SallePS
    RES = getattr(sys, '_MEIPASS', os.path.dirname(os.path.abspath(sys.executable)))
    BASE = os.path.join(os.environ.get('LOCALAPPDATA') or os.path.expanduser('~'), 'SallePS')
    os.makedirs(BASE, exist_ok=True)
else:
    RES = BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(BASE, 'salle_data.json')
HTML = os.path.join(RES, 'index.html')
PORT = int(os.environ.get('SALLE_PORT', '8080'))
POLL_SECONDS = 2
CONSOLE_POLL_SECONDS = 3
GAME_CONFIRM_MS = 5000           # le jeu doit être vu 5 s avant de démarrer le chrono
PS4_PORT = int(os.environ.get('SALLE_PS4_PORT', '987'))
PS5_PORT = int(os.environ.get('SALLE_PS5_PORT', '9302'))
PS4_SRCH = b'SRCH * HTTP/1.1\ndevice-discovery-protocol-version:00020020\n'
PS5_SRCH = b'SRCH * HTTP/1.1\ndevice-discovery-protocol-version:00030010\n'

LOCK = threading.RLock()
CTX = threading.local()   # appareil qui fait la requête en cours
SESS = {}                 # appareil -> {'name', 'since', 'last'} : qui est connecté SUR CET appareil
FAILS = {}                # appareil -> heures des codes faux récents
LOCKS = {}                # appareil -> fin du blocage
ADMIN_IDLE_MS = 10 * 60000   # l'admin est déconnecté après 10 min sans action
FAIL_MAX, FAIL_WINDOW_MS, LOCK_MS = 5, 10 * 60000, 5 * 60000
CLOCK_JUMP_S = 90
POOL = ThreadPoolExecutor(max_workers=12)
LIVE = {}       # id poste -> état de la prise {'online','on','watts','err','ts'}
LIVEC = {}      # id poste -> état de la console {'online','power','app','tid','name','ts'}
GAMEWATCH = {}  # id poste -> {'first','last','name'}
LAST_CMD = {}   # id poste -> heure du dernier ordre envoyé à la prise
SIMU = {}       # prises simulées
SIMUC = {}      # consoles simulées : id poste -> nom du jeu ('' = menu)
GEN = {}        # ip -> génération Shelly détectée (1 ou 2)
FLAGS = {}      # id poste -> alertes déjà envoyées pour l'état en cours
LAST_POLL = {}  # id poste -> heure de la dernière lecture console
LAST_BEAT = [0]
PAUSE_GAME_ALERT_MS = 120000     # jeu sur un poste libre (sans chrono)
OFFLINE_GRACE_MS = 30000        # console muette moins de 30 s : réponse perdue, on ne change rien
BLOCK_CLEAR_MS = 10000          # jeu vu fermé 10 s de suite après un encaissement
OFFLINE_SINCE = {}
CLOSED_SINCE = {}
UNPAID_ALERT_MS = 600000         # partie finie mais pas encaissée
APP_GAP_ALERT_MS = 180000        # appli arrêtée plus de 3 min
APP_VERSION = '2026-12-17v'
LASTRAW = {}    # ip -> dernière réponse brute d'une console (pour le rapport de test)
ERRORS = collections.deque(maxlen=30)
CLOUD_FILE = os.path.join(BASE, 'cloud.json')
LOG_FILE = os.path.join(BASE, 'salle_log.txt')
APP_MODE = '--app' in sys.argv or FROZEN       # lancé comme logiciel (icône du bureau, sans fenêtre noire)
NO_WINDOW = '--no-window' in sys.argv
SERVER = None
CLOUD_SECONDS = 10
CLOUD = {'enabled': False, 'ok': False, 'ts': 0, 'err': ''}


def now_ms():
    return int(time.time() * 1000)


def log_err(msg):
    print(msg)
    ERRORS.appendleft('%s %s' % (time.strftime('%H:%M:%S'), str(msg)[:200]))


# ---------------------------------------------------------------- données
def new_poste(i):
    return {'id': i, 'name': 'Poste %d' % i, 'price': None, 'status': 'idle',
            'acc': 0, 'seg': 0, 'start': 0, 'limit': 0, 'cut': False,
            'autop': False, 'auto': False, 'pending': 0, 'game': '', 'block_app': '', 'block_since': 0, 'due': [],
            'plug': {'type': 'none', 'ip': ''},
            'console': {'type': 'none', 'ip': '', 'auto': True}}


LAYOUT = [  # (nom, prix pour 15 min en DA, type de console)
    ('PS4 - 1', 50, 'ps4'), ('PS4 - 2', 50, 'ps4'), ('PS4 - 3', 50, 'ps4'),
    ('PS4 - 4', 50, 'ps4'), ('PS4 - 5', 50, 'ps4'),
    ('PS4 Pro - 1', 60, 'ps4'), ('PS4 Pro - 2', 60, 'ps4'),
    ('PS5 - 1', 80, 'ps5'), ('PS5 - 2', 80, 'ps5'),
]
VERSION = 5


def find_in(s, pid):
    for p in s['postes']:
        if p['id'] == pid:
            return p
    return None


def migrate(s):
    v = s.get('version', 1)
    if v < 2:  # tarifs de la salle : 9 postes, prix par 15 min, en dinars
        s['settings'].update(price=20000, currency='DA', rounding='15', decimals=0)
        for i, (name, per15, _) in enumerate(LAYOUT, start=1):
            p = find_in(s, i)
            if not p:
                p = new_poste(i)
                s['postes'].append(p)
            p['name'] = name
            p['price'] = per15 * 4 * 100  # centimes par heure
        while len(s['postes']) > len(LAYOUT) and s['postes'][-1]['status'] == 'idle':
            s['postes'].pop()
    if v < 3:  # détection des consoles
        for i, (_, _, ctype) in enumerate(LAYOUT, start=1):
            p = find_in(s, i)
            if p and p.get('console', {}).get('type', 'none') == 'none':
                p['console'] = {'type': ctype, 'ip': '', 'auto': True}
    if v < 5 or not s.get('tariffs'):  # grille tarifaire par type de poste
        s['tariffs'] = tariffs_from_old(s)
    if v < 4:  # pas de prises : on retire les prises simulées de test
        for p in s['postes']:
            if p.get('plug', {}).get('type') == 'simu':
                p['plug'] = {'type': 'none', 'ip': ''}
    for p in s['postes']:
        p.setdefault('due', [])
    s['version'] = VERSION


def guess_cat(p):
    n = p['name'].lower()
    if 'ps5' in n or p.get('console', {}).get('type') == 'ps5':
        return 'ps5'
    return 'ps4pro' if 'pro' in n else 'ps4'


def tariffs_from_old(s):
    """Construit la grille tarifaire à partir des anciens prix (par poste, par heure)."""
    st = s['settings']
    step = int(st.get('rounding') or 15)
    mode = 'tranche'
    if step == 1:
        mode, step = 'minute', 15
    cats, pc = {}, {}
    for p in s['postes']:
        c = guess_cat(p)
        pc[str(p['id'])] = c
        hour = p['price'] if p.get('price') is not None else st.get('price', 20000)
        cats.setdefault(c, int(round(hour * step / 60.0)))
    base = {'ps4': 5000, 'ps4pro': 6000, 'ps5': 8000}
    return {'version': 1, 'by': '', 'mode': mode, 'step': step,
            'overflow_max': int(st.get('overflow_max') or 0), 'overflow_fee': int(st.get('overflow_fee') or 0),
            'min_minutes': 0, 'round_to': 1000,
            'categories': [{'id': 'ps4', 'name': 'PS4', 'price': cats.get('ps4', base['ps4'])},
                           {'id': 'ps4pro', 'name': 'PS4 Pro', 'price': cats.get('ps4pro', base['ps4pro'])},
                           {'id': 'ps5', 'name': 'PS5', 'price': cats.get('ps5', base['ps5'])}],
            'games': [], 'postes': pc}


def clean_tariffs(t, postes):
    """Vérifie une grille tarifaire reçue (de l'écran ou d'Internet). Renvoie (grille, erreur)."""
    if not isinstance(t, dict):
        return None, 'Grille tarifaire invalide.'
    out = {'mode': 'minute' if t.get('mode') == 'minute' else 'tranche'}
    try:
        out['step'] = min(120, max(1, int(t.get('step') or 15)))
        out['overflow_max'] = min(out['step'] - 1, max(0, int(t.get('overflow_max') or 0)))
        out['overflow_fee'] = max(0, int(t.get('overflow_fee') or 0))
        out['min_minutes'] = min(240, max(0, int(t.get('min_minutes') or 0)))
        out['round_to'] = max(1, int(t.get('round_to') or 100))
    except (TypeError, ValueError):
        return None, 'Grille tarifaire invalide.'
    cats, seen = [], set()
    for c in (t.get('categories') or [])[:20]:
        cid = str(c.get('id') or '').strip()[:20]
        name = str(c.get('name') or '').strip()[:20]
        price = c.get('price')
        if not cid or not name or cid in seen:
            continue
        if not isinstance(price, (int, float)) or price < 0:
            return None, 'Prix manquant pour %s.' % name
        seen.add(cid)
        cats.append({'id': cid, 'name': name, 'price': int(price)})
    if not cats:
        return None, 'Il faut au moins un type de poste.'
    out['categories'] = cats
    games = []
    for g in (t.get('games') or [])[:50]:
        m = str(g.get('match') or '').strip()[:40]
        if not m:
            continue
        try:
            free = int(g.get('free_min') or 0)
        except (TypeError, ValueError):
            free = 0
        games.append({'match': m, 'free_min': min(60, max(0, free))})
    out['games'] = games
    pc = {}
    old = t.get('postes') or {}
    for p in postes:
        c = old.get(str(p['id']))
        pc[str(p['id'])] = c if c in seen else (guess_cat(p) if guess_cat(p) in seen else cats[0]['id'])
    out['postes'] = pc
    return out, None


def defaults():
    postes = [new_poste(i) for i in range(1, len(LAYOUT) + 1)]
    s = {'settings': {'price': 20000, 'currency': 'DA', 'rounding': '15', 'decimals': 0,
                      'grace': 2, 'threshold': 15, 'game_grace': 60, 'auto_checkout': 2,
                      'owner_hash': '', 'employees': [], 'pause_alert': 10,
                      'overflow_max': 5, 'overflow_fee': 2000, 'watt_game': 75,
                      'watt_confirm': 30, 'close_time': '', 'long_alert': 4,
                      'brand_name': '', 'brand_logo': ''},
         'postes': postes, 'history': [], 'alerts': [], 'days': [], 'version': 1,
         'journal': [], 'detected': {}, 'paused_seen': {}, 'operator': {'name': '', 'since': 0}, 'last_seen': 0,
         'devices': {}, 'outbox': []}
    migrate(s)
    return s


def find_old_install():
    """Première fois en .exe sans données : cherche l'ancien dossier SallePS (salle_data.json le plus récent)."""
    home = os.path.expanduser('~')
    roots = [os.path.join(home, 'Desktop'), os.path.join(home, 'Bureau'), os.path.join(home, 'Downloads'),
             os.path.join(home, 'Documents'), os.path.join(home, 'OneDrive')]
    found = []
    for r in dict.fromkeys(roots):
        if not os.path.isdir(r):
            continue
        depth0 = r.rstrip('\\/').count(os.sep)
        for dirpath, dirs, files in os.walk(r):
            if dirpath.count(os.sep) - depth0 >= 4:
                dirs[:] = []
            if 'salle_data.json' in files and os.path.normcase(dirpath) != os.path.normcase(BASE):
                pth = os.path.join(dirpath, 'salle_data.json')
                found.append((os.path.getmtime(pth), dirpath))
    return max(found)[1] if found else None


def adopt_old_install():
    if not FROZEN or os.path.exists(DATA):
        return
    try:
        import shutil
        old = find_old_install()
        if not old:
            return
        shutil.copy2(os.path.join(old, 'salle_data.json'), DATA)
        if not os.path.exists(os.path.join(BASE, 'cloud.json')) and os.path.exists(os.path.join(old, 'cloud.json')):
            shutil.copy2(os.path.join(old, 'cloud.json'), os.path.join(BASE, 'cloud.json'))
        bat = os.path.join(old, 'Lancer-Salle-PS.bat')   # deux programmes = données différentes
        if os.path.exists(bat):
            os.replace(bat, bat + '.ancien')
        print('Données reprises depuis %s' % old)
    except Exception as e:
        print('Reprise des anciennes données impossible : %s' % e)


adopt_old_install()


def load():
    try:
        with open(DATA, encoding='utf-8') as f:
            s = json.load(f)
        d = defaults()
        for k, v in d['settings'].items():
            s.setdefault('settings', {}).setdefault(k, v)
        s.setdefault('history', [])
        s.setdefault('alerts', [])
        s.setdefault('days', [])
        s.setdefault('journal', [])
        s.setdefault('detected', {})
        s.setdefault('paused_seen', {})
        s.setdefault('operator', {'name': '', 'since': 0})
        s.setdefault('last_seen', 0)
        s.setdefault('devices', {})
        s.setdefault('outbox', [])
        ref = new_poste(0)
        for p in s.get('postes', []):
            for k, v in ref.items():
                if k not in p:
                    p[k] = json.loads(json.dumps(v))
        migrate(s)
        return s
    except FileNotFoundError:
        return defaults()
    except Exception as e:
        bak = DATA + '.illisible-%d' % int(time.time())
        try:
            os.replace(DATA, bak)
        except Exception:
            pass
        print('!! Fichier de données illisible (%s), mis de côté : %s' % (e, bak))
        return defaults()


STATE = load()


def save():
    tmp = DATA + '.tmp'
    with open(tmp, 'w', encoding='utf-8') as f:
        json.dump(STATE, f, ensure_ascii=False, indent=1)
    os.replace(tmp, DATA)


def find(pid):
    return find_in(STATE, pid)


def elapsed(p, t=None):
    t = t or now_ms()
    return p['acc'] + (t - p['seg'] if p['status'] == 'running' else 0)


def norm_name(x):
    """« Call of Duty®: Black Ops 4 » -> « call of duty black ops 4 » (pour comparer les noms de jeux)."""
    return re.sub(r'[\W_]+', ' ', str(x or '').lower()).strip()


def tariff_price(p, game=None):
    """Prix d'une tranche (centimes) pour ce poste. Renvoie (prix, type)."""
    T = STATE['tariffs']
    cid = T['postes'].get(str(p['id'])) or T['categories'][0]['id']
    cat = next((c for c in T['categories'] if c['id'] == cid), T['categories'][0])
    return cat['price'], cat['id']


def free_ms(p, game=None):
    """Minutes offertes au début du jeu (ex : choix des équipes), en ms."""
    g = norm_name(p.get('game') if game is None else game)
    if not g:
        return 0
    for gm in STATE['tariffs'].get('games', []):
        m = norm_name(gm.get('match'))
        if m and m in g:
            return int(gm.get('free_min') or 0) * 60000
    return 0


def price_of(p):
    return p['price'] if p['price'] is not None else STATE['settings']['price']


def bill(p, ms):
    """Calcul du prix selon la grille tarifaire.
    Par tranche : tranches pleines + petit dépassement à prix fixe.
    À la minute : minutes commencées × (prix de la tranche / durée), arrondi.
    Renvoie (centimes, tranches ou minutes, centimes de dépassement)."""
    T = STATE['tariffs']
    step = int(T.get('step') or 15)
    price = tariff_price(p)[0]
    ms = ms - free_ms(p)          # minutes offertes au début du jeu
    if ms <= 0:
        return 0, 0, 0
    if T.get('mode') == 'minute':
        mins = max(int(math.ceil(ms / 60000.0 - 1e-9)), int(T.get('min_minutes') or 0))
        r = int(T.get('round_to') or 100)
        c = int(math.ceil(mins * price / float(step) / r - 1e-9) * r)
        return c, mins, 0
    step_ms = step * 60000
    full = int(ms // step_ms)
    rest = ms - full * step_ms
    om = int(T.get('overflow_max') or 0) * 60000
    fee = int(T.get('overflow_fee') or 0)
    extra = 0
    if rest > 0:
        if full >= 1 and om and rest <= om:
            extra = fee            # petit dépassement (prolongation...) : prix fixe
        else:
            full += 1              # sinon : une tranche de plus
    return full * price + extra, full, extra


def amount_cents(p, ms):
    return bill(p, ms)[0]


def money(c):
    d = STATE['settings'].get('decimals', 2)
    return ('%.*f' % (d, c / 100.0)).replace('.', ',') + ' ' + STATE['settings']['currency']


def close_day(counted=None):
    for p in STATE['postes']:
        for d in p.get('due') or []:
            STATE['history'].insert(0, {'pid': p['id'], 'poste': p['name'], 'start': d['start'], 'end': d['end'],
                                        'ms': d['ms'], 'amount': 0, 'calc': d['amount'], 'game': d.get('game', ''),
                                        'cancelled': True, 'unpaid': True, 'by': who()})
            alert(p, 'Fermeture : partie jamais encaissée (%s, %s).' % (fmt_min(d['ms']), money(d['amount'])))
        p['due'] = []
    h = STATE['history']
    expected = sum(e['amount'] for e in h)
    det = {}
    for p in STATE['postes']:
        d = STATE['detected'].get(str(p['id']), 0)
        if d:
            det[p['name']] = {'detected': d, 'billed': billed_ms_today(p),
                              'paused': STATE['paused_seen'].get(str(p['id']), 0)}
    ecart = None if counted is None else counted - expected
    event('cloture', amount=counted, calc=expected,
          detail='écart %s' % (money(ecart) if ecart is not None else '?'))
    if counted is not None:
        journal('Caisse', 'Fermeture de caisse',
                'compté %s, attendu %s, écart %s' % (money(counted), money(expected), money(ecart)))
        if ecart != 0:
            alert('Caisse', 'Écart de caisse à la fermeture : %s (compté %s, attendu %s).'
                  % (money(ecart), money(counted), money(expected)))
    if h or STATE['journal']:
        by = {}
        if not h:
            h = []
        for e in h:
            b = by.setdefault(e['poste'], {'n': 0, 'ms': 0, 'c': 0})
            if not e.get('cancelled'):
                b['n'] += 1
                b['c'] += e['amount']
            b['ms'] += e['ms']
        STATE['days'].insert(0, {
            'from': min([e['start'] for e in h] + [j['ts'] for j in STATE['journal']] or [now_ms()]), 'to': now_ms(),
            'total': sum(e['amount'] for e in h),
            'count': sum(1 for e in h if not e.get('cancelled')),
            'cancelled': sum(1 for e in h if e.get('cancelled')),
            'lost': sum(e.get('calc', 0) for e in h if e.get('cancelled')),
            'discount': sum(max(0, e.get('calc', e['amount']) - e['amount']) for e in h if not e.get('cancelled')),
            'byPoste': by, 'entries': h, 'journal': STATE['journal'][:400],
            'detected': det, 'counted': counted, 'expected': expected, 'ecart': ecart,
            'closedBy': who()})
        del STATE['days'][90:]
    STATE['history'] = []
    STATE['journal'] = []
    SESS.clear()     # fin de journée : tout le monde est déconnecté
    STATE['operator'] = {'name': '', 'since': 0}
    STATE['detected'] = {}
    STATE['paused_seen'] = {}


def is_lan(ip):
    try:
        a = ipaddress.ip_address(ip)
        if a.version == 6 and a.ipv4_mapped:
            a = a.ipv4_mapped
        return a.is_private or a.is_loopback or a.is_link_local
    except ValueError:
        return False


def is_local(ip):
    try:
        a = ipaddress.ip_address(ip)
        if a.version == 6 and a.ipv4_mapped:
            a = a.ipv4_mapped
        return a.is_loopback
    except ValueError:
        return False


def dev_hash(tok):
    return hashlib.sha256(('salle-dev:' + tok).encode('utf-8')).hexdigest()


def cur_dev():
    return getattr(CTX, 'dev', None)


def dev_name(d=None):
    d = cur_dev() if d is None else d
    if not d:
        return 'PC (auto)'
    if d == 'local':
        return 'PC de la salle'
    return (STATE['devices'].get(d) or {}).get('name') or 'appareil ?'


def session():
    d = cur_dev()
    s = SESS.get(d) if d else None
    if s and s['name'] == 'Admin' and now_ms() - s['last'] > ADMIN_IDLE_MS:
        SESS.pop(d, None)   # admin inactif : déconnecté
        if STATE['operator'].get('name') == 'Admin' and STATE['operator'].get('dev') == dev_name(d):
            STATE['operator'] = {'name': '', 'since': 0}
        s = None
    return s


def who():
    s = session()
    return s['name'] if s else ''


def touch_session():
    s = session()
    if s:
        s['last'] = now_ms()


# ---- codes : blocage après plusieurs erreurs
def lock_key():
    return cur_dev() or ('ip:' + str(getattr(CTX, 'ip', '?')))


def locked_msg():
    left = LOCKS.get(lock_key(), 0) - now_ms()
    if left > 0:
        return 'Trop de codes faux sur cet appareil : réessaie dans %d min.' % max(1, int(math.ceil(left / 60000.0)))
    return None


def bad_code(what):
    k, t = lock_key(), now_ms()
    lst = [x for x in FAILS.get(k, []) if t - x < FAIL_WINDOW_MS] + [t]
    FAILS[k] = lst
    journal('Caisse', 'Code refusé', '%s · %s' % (what, dev_name()), by='?')
    event('code_refuse', detail='%s · %s' % (what, dev_name()), by='?')
    if len(lst) >= FAIL_MAX:
        LOCKS[k] = t + LOCK_MS
        FAILS[k] = []
        alert('Sécurité', '%d codes faux sur « %s » (%s) : appareil bloqué %d min.'
              % (FAIL_MAX, dev_name(), what, LOCK_MS // 60000))
    save()


def good_code():
    FAILS.pop(lock_key(), None)


def pin_hash(pin):
    salt = secrets.token_hex(8)
    h = hashlib.pbkdf2_hmac('sha256', str(pin).strip().encode('utf-8'), salt.encode('ascii'), 120000).hex()
    return 'pbkdf2$%s$%s' % (salt, h)


def pin_ok(pin, stored):
    if not stored or pin is None or str(pin).strip() == '':
        return False
    if stored.startswith('pbkdf2$'):
        _, salt, h = stored.split('$', 2)
        x = hashlib.pbkdf2_hmac('sha256', str(pin).strip().encode('utf-8'), salt.encode('ascii'), 120000).hex()
        return hmac.compare_digest(x, h)
    return hmac.compare_digest(hpin(pin), stored)   # ancien format


def owner_ok(code):
    st = STATE['settings']
    if not pin_ok(code, st.get('owner_hash')):
        return False
    if not st['owner_hash'].startswith('pbkdf2$'):
        st['owner_hash'] = pin_hash(code)   # mise à niveau du format
    return True


# ---- journal sécurisé (envoyé sur Supabase, impossible à modifier)
def event(kind, poste='', amount=None, calc=None, ms=None, detail='', by=None):
    e = {'uid': uuid.uuid4().hex, 'ts': now_ms(), 'kind': kind,
         'poste': poste if isinstance(poste, str) else (poste.get('name') if isinstance(poste, dict) else str(poste)),
         'amount': amount, 'calc': calc, 'ms': ms, 'by': who() if by is None else by,
         'dev': dev_name(), 'detail': str(detail or '')[:400]}
    ob = STATE.setdefault('outbox', [])
    ob.append(e)
    del ob[:-3000]
    return e['uid']


def alert(p, msg):
    name = p['name'] if isinstance(p, dict) else str(p)
    STATE['alerts'].insert(0, {'ts': now_ms(), 'poste': name, 'msg': msg, 'by': who()})
    event('alerte', name, detail=msg)
    del STATE['alerts'][30:]


def journal(p, action, detail='', by=None):
    name = p['name'] if isinstance(p, dict) else str(p or '')
    STATE['journal'].insert(0, {'ts': now_ms(), 'by': who() if by is None else by,
                                'poste': name, 'action': action, 'detail': detail})
    del STATE['journal'][800:]


def hpin(x):
    return hashlib.sha256(('salle-ps:' + str(x or '').strip()).encode('utf-8')).hexdigest()


def needs_operator():
    st = STATE['settings']
    return bool(st.get('owner_hash') or st.get('employees'))


def public_settings():
    st = {k: v for k, v in STATE['settings'].items() if k not in ('owner_hash', 'employees', 'brand_logo')}
    logo = STATE['settings'].get('brand_logo') or ''
    st['brand_logo_v'] = hashlib.sha1(logo.encode('ascii', 'ignore')).hexdigest()[:10] if logo else ''
    st['locked'] = bool(STATE['settings'].get('owner_hash'))
    st['employees'] = [e['name'] for e in STATE['settings'].get('employees', [])]
    return st


def billed_ms_today(p):
    ms = sum(e['ms'] for e in STATE['history']
             if not e.get('cancelled') and (e.get('pid') == p['id'] if e.get('pid') is not None else e['poste'] == p['name']))
    if p['status'] in ('running', 'paused'):
        ms += elapsed(p)
    ms += sum(d['ms'] for d in p.get('due') or [])
    return ms


def plug_base(plug):
    return (plug.get('type') or 'none').split('-')[0]


def is_measure(p):
    """Prise de MESURE (PS5) : sert à voir si on joue, ne coupe jamais le courant."""
    return (p['plug'].get('type') or '').endswith('-measure')


def screen_plug(p):
    """Prise qui allume / coupe l'écran."""
    return p['plug'].get('type') in ('shelly', 'simu')


def can_see_game(p):
    c = p['console']
    return c['type'] == 'simu' or (c['type'] == 'ps4' and c.get('ip')) or is_measure(p)


def detects_game(p):
    """Poste dont le chrono suit automatiquement le jeu (PS4 réglée, PS5 avec prise de mesure, simulation)."""
    return bool(p['console'].get('auto') and can_see_game(p))


def reset(p):
    p.update(status='idle', acc=0, seg=0, start=0, limit=0, cut=False,
             autop=False, auto=False, pending=0, game='')
    GAMEWATCH.pop(p['id'], None)


# ---------------------------------------------------------------- consoles (PS4 / PS5)
def parse_ddp(data):
    """Réponse de découverte PlayStation -> dict."""
    lines = data.decode('utf-8', 'replace').replace('\r', '').split('\n')
    info = {'code': '', 'fields': {}}
    if lines and lines[0].startswith('HTTP/'):
        parts = lines[0].split(' ', 2)
        info['code'] = parts[1] if len(parts) > 1 else ''
    for ln in lines[1:]:
        if ':' in ln:
            k, v = ln.split(':', 1)
            info['fields'][k.strip().lower()] = v.strip()
    return info


def ddp_to_live(info):
    f = info['fields']
    awake = info['code'] == '200'
    return {'online': True, 'power': 'on' if awake else 'standby',
            'app': f.get('running-app-name', '') if awake else '',
            'tid': f.get('running-app-titleid', '') if awake else '',
            'name': f.get('host-name', ''), 'kind': f.get('host-type', '')}


def ddp_query(targets, timeout=1.2):
    """targets : liste de (ip, port, message). Renvoie {ip: info}."""
    out = {}
    if not targets:
        return out
    expected = {ip for ip, _, _ in targets if not ip.endswith('.255')}
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        sock.bind(('', 0))
        for ip, port, msg in targets:
            try:
                sock.sendto(msg, (ip, port))
            except OSError:
                pass
        end = time.time() + timeout
        while time.time() < end:
            sock.settimeout(max(0.05, end - time.time()))
            try:
                data, addr = sock.recvfrom(2048)
            except socket.timeout:
                break
            except OSError:
                break
            LASTRAW[addr[0]] = {'ts': now_ms(), 'text': data.decode('utf-8', 'replace')[:500]}
            info = parse_ddp(data)
            if info['code']:
                out[addr[0]] = info
            if expected and expected <= set(out):
                break  # toutes les consoles ont répondu
    finally:
        sock.close()
    return out


def discover():
    """Cherche toutes les PlayStation du réseau."""
    found = ddp_query([('255.255.255.255', PS4_PORT, PS4_SRCH),
                       ('255.255.255.255', PS5_PORT, PS5_SRCH)], timeout=2.5)
    res = []
    for ip, info in sorted(found.items()):
        l = ddp_to_live(info)
        res.append({'ip': ip, 'name': l['name'], 'type': l['kind'] or '?',
                    'power': l['power'], 'app': l['app']})
    return res


def console_poll():
    with LOCK:
        posts = [(p['id'], dict(p['console'])) for p in STATE['postes']
                 if p['console']['type'] != 'none' and not is_measure(p)]
        measured = [(p['id'], dict(LIVE.get(p['id']) or {})) for p in STATE['postes'] if is_measure(p)]
        thr = float(STATE['settings'].get('watt_game') or 75)
    targets, by_ip = [], {}
    for pid, c in posts:
        if c['type'] in ('ps4', 'ps5') and c.get('ip'):
            ip = c['ip'].strip()
            port, msg = (PS4_PORT, PS4_SRCH) if c['type'] == 'ps4' else (PS5_PORT, PS5_SRCH)
            targets.append((ip, port, msg))
            by_ip.setdefault(ip, []).append(pid)
    found = ddp_query(targets)
    t = now_ms()
    res = {}
    for pid, c in posts:
        if c['type'] == 'simu':
            g = SIMUC.get(pid, '')
            res[pid] = {'online': True, 'power': 'on', 'app': g, 'tid': 'SIMU' if g else '',
                        'name': 'Simulation', 'kind': 'PS4', 'ts': t}
        elif not c.get('ip') and c['type'] == 'ps5':
            res[pid] = {'online': False, 'soft': True, 'err': 'PS5 : chrono manuel (pas de prise de mesure)', 'ts': t}
        elif not c.get('ip'):
            res[pid] = {'online': False, 'err': 'Adresse IP à régler', 'ts': t}
        else:
            info = found.get(c['ip'].strip())
            if info:
                r = ddp_to_live(info)
                if c['type'] == 'ps5':
                    r['app'] = ''  # la PS5 ne donne pas le jeu en cours
                r['ts'] = t
                res[pid] = r
            else:
                res[pid] = {'online': False, 'err': 'Console éteinte ou introuvable', 'ts': t}
    for pid, L in measured:  # PS5 : jeu détecté par la consommation électrique
        if not L:
            res[pid] = {'online': False, 'err': 'Prise de mesure : lecture…', 'ts': t}
        elif not L.get('online'):
            res[pid] = {'online': False, 'err': 'Prise de mesure injoignable', 'ts': t}
        else:
            w = float(L.get('watts') or 0)
            res[pid] = {'online': True, 'power': 'on' if (L.get('on') and w >= 8) else 'standby',
                        'app': 'Jeu PS5' if w >= thr else '', 'tid': '',
                        'name': '', 'kind': 'PS5', 'via': 'watts', 'watts': round(w), 'ts': t}
    return res


def apply_game_rules(t):
    """Démarre / met en pause les chronos selon le jeu détecté. Appelé sous LOCK."""
    changed = False
    gg = int(STATE['settings'].get('game_grace') or 60) * 1000
    for p in STATE['postes']:
        can_see = can_see_game(p)
        L = LIVEC.get(p['id'])
        if not can_see or not L:
            GAMEWATCH.pop(p['id'], None)
            LAST_POLL.pop(p['id'], None)
            continue
        # Une réponse perdue de la console (Wi-Fi) n'est pas « jeu fermé » :
        # on attend 30 s sans réponse avant de la considérer comme éteinte.
        if not L.get('online') and not L.get('soft') and not is_measure(p) and can_see_game(p):
            OFFLINE_SINCE.setdefault(p['id'], t)
            if t - OFFLINE_SINCE[p['id']] < OFFLINE_GRACE_MS:
                continue
        else:
            OFFLINE_SINCE.pop(p['id'], None)
        in_game = bool(L.get('online') and L.get('power') == 'on' and L.get('app'))
        # 0) jeu resté ouvert après un encaissement : on attend qu'il soit VRAIMENT fermé
        #    (au moins 10 s de suite) ou qu'un autre jeu démarre
        if in_game:
            CLOSED_SINCE.pop(p['id'], None)
        else:
            CLOSED_SINCE.setdefault(p['id'], t)
        closed_ok = not in_game and t - CLOSED_SINCE.get(p['id'], t) >= BLOCK_CLEAR_MS
        if p.get('block_app') and (closed_ok or (in_game and L.get('app') != p['block_app'])
                                   or p['status'] != 'idle'):
            p['block_app'] = ''
            changed = True
        blocked = bool(p.get('block_app')) and p['status'] == 'idle'
        # 1) temps de jeu vu sur la console, compté à part (contrôle)
        last = LAST_POLL.get(p['id'])
        LAST_POLL[p['id']] = t
        if in_game and not blocked and last and 0 < t - last < 20000:
            k = str(p['id'])
            STATE['detected'][k] = STATE['detected'].get(k, 0) + (t - last)
            if p['status'] == 'paused' and not p['autop']:  # pause demandée à la caisse, jeu resté ouvert
                STATE['paused_seen'][k] = STATE['paused_seen'].get(k, 0) + (t - last)
        # 2) alertes de contrôle
        if check_fraud(p, in_game, L, t):
            changed = True
        if not detects_game(p):
            GAMEWATCH.pop(p['id'], None)
            continue
        w = GAMEWATCH.setdefault(p['id'], {'first': None, 'last': None, 'name': ''})
        if in_game:
            if w['first'] is None or w['name'] != L['app']:
                w['first'] = t   # nouveau jeu : on recommence à compter d'ici
            w['last'] = t
            w['name'] = L['app']
        else:
            w['first'] = None
        confirm = (int(STATE['settings'].get('watt_confirm') or 30) * 1000) if is_measure(p) else GAME_CONFIRM_MS
        stable = in_game and t - w['first'] >= confirm

        if p['status'] == 'idle' and blocked:
            pass   # même jeu encore ouvert après l'encaissement : pas de redémarrage automatique
        elif p['status'] in ('idle', 'armed') and stable:
            was_idle = p['status'] == 'idle'
            # poste préparé : on ne compte jamais avant le moment où la caisse l'a préparé
            begin = w['first'] if was_idle else max(w['first'], p['start'])
            p.update(status='running', acc=0, seg=begin, start=begin,
                     limit=p['pending'] or 0, cut=False, autop=False, auto=True,
                     pending=0, game=w['name'])
            if was_idle:
                what = 'Jeu détecté sur la PS5 (consommation électrique)' if is_measure(p) else 'Jeu lancé (%s)' % w['name']
                alert(p, '%s sans passer par la caisse : chrono démarré automatiquement.' % what)
            journal(p, 'Démarrage automatique', 'jeu : %s' % w['name'], by='Auto')
            command(p, True)
            changed = True
        elif p['status'] == 'running':
            if in_game and p['game'] != L['app']:
                p['game'] = L['app']
                changed = True
            if (not in_game and w['last'] and w['last'] >= p['seg']
                    and t - w['last'] >= gg):
                p['acc'] = p['acc'] + (w['last'] - p['seg'])
                p['status'] = 'paused'
                p['autop'] = True
                p['pause_ts'] = w['last']
                alert(p, 'Plus de jeu depuis %d s : chrono en pause (à encaisser ou reprendre).'
                      % (gg // 1000))
                journal(p, 'Pause automatique', 'jeu quitté (%s)' % fmt_min(p['acc']), by='Auto')
                changed = True
        elif p['status'] == 'paused' and p['autop'] and not p['cut'] and stable:
            # le joueur a quitté le jeu, puis un jeu est relancé : NOUVELLE partie à partir de 0.
            # L'ancienne partie n'est pas perdue : elle reste « à encaisser » sur le poste.
            old = park_due(p, t)
            begin = max(w['first'], p.get('pause_ts') or 0)
            p.update(status='running', acc=0, seg=begin, start=begin, limit=0, cut=False,
                     autop=False, auto=True, pending=0, game=w['name'])
            alert(p, 'Nouvelle partie (%s) : chrono reparti de 0. La partie d\'avant (%s, %s) est À ENCAISSER.'
                  % (w['name'], fmt_min(old['ms']), money(old['amount'])))
            journal(p, 'Nouvelle partie', 'jeu : %s · partie d\'avant à encaisser : %s'
                    % (w['name'], money(old['amount'])), by='Auto')
            changed = True
    return changed


def park_due(p, t):
    """Met la partie en pause de côté (à encaisser) et la sort du chrono. Sous LOCK."""
    ms = p['acc']
    d = {'start': p['start'], 'end': p.get('pause_ts') or t, 'ms': ms,
         'amount': amount_cents(p, ms), 'game': p.get('game', ''),
         'cat': tariff_price(p)[1], 'free': free_ms(p)}
    p.setdefault('due', []).append(d)
    p['pause_ts'] = 0
    return d


def fmt_min(ms):
    m = int(round(ms / 60000.0))
    return '%d h %02d' % (m // 60, m % 60) if m >= 60 else '%d min' % m


def auto_checkout(t):
    """Jeu fermé et pas encaissé après N minutes : encaissement automatique (montant de l'appli)."""
    mins = int(STATE['settings'].get('auto_checkout') or 0)
    if mins <= 0:
        return False
    lim = mins * 60000
    changed = False

    def book(p, start, end, ms, calc, game, cat, free):
        uid = event('encaisse', p, calc, calc, ms, 'automatique' + (' · ' + game if game else ''), by='Auto')
        STATE['history'].insert(0, {'pid': p['id'], 'poste': p['name'], 'start': start, 'end': end, 'ms': ms,
                                    'amount': calc, 'calc': calc, 'game': game, 'by': 'Auto', 'auto': True,
                                    'cat': cat, 'free': free, 'uid': uid})
        journal(p, 'Encaissé automatiquement', '%s pour %s' % (money(calc), fmt_min(ms)), by='Auto')
        alert(p, 'Jeu fermé, pas encaissé depuis %d min : encaissé automatiquement %s (%s). Prends l\'argent au joueur.'
              % (mins, money(calc), fmt_min(ms)))

    for p in STATE['postes']:
        if (p['status'] == 'paused' and p.get('autop') and not p.get('cut')
                and p.get('pause_ts') and t - p['pause_ts'] >= lim):
            ms = p['acc']
            calc = amount_cents(p, ms)
            if calc > 0:
                book(p, p['start'], p['pause_ts'], ms, calc, p.get('game', ''), tariff_price(p)[1], free_ms(p))
            else:
                journal(p, 'Fermé automatiquement', '0 DA (%s)' % fmt_min(ms), by='Auto')
            reset(p)
            p['pause_ts'] = 0
            changed = True
        due = p.get('due') or []
        for d in list(due):
            if t - (d.get('end') or t) >= lim:
                if d['amount'] > 0:
                    book(p, d['start'], d['end'], d['ms'], d['amount'], d.get('game', ''), d.get('cat'), d.get('free', 0))
                due.remove(d)
                changed = True
    if changed:
        save()
    return changed


def closing_and_long(t):
    """Heure de fermeture : arrête tous les chronos. Session très longue : alerte. Sous LOCK."""
    st = STATE['settings']
    changed = False
    ct = st.get('close_time') or ''
    if ct:
        lt = time.localtime(t / 1000)
        hh, mm = int(ct[:2]), int(ct[3:])
        mins_now, mins_close = lt.tm_hour * 60 + lt.tm_min, hh * 60 + mm
        day = time.strftime('%Y-%m-%d', lt)
        if 0 <= mins_now - mins_close <= 10 and STATE.get('closed_auto_day') != day:
            STATE['closed_auto_day'] = day
            for p in STATE['postes']:
                if p['status'] in ('running', 'armed'):
                    if p['status'] == 'running':
                        p['acc'] = elapsed(p, t)
                        p.update(status='paused', autop=False)
                    else:
                        reset(p)
                    command(p, False)
                    alert(p, 'Heure de fermeture (%s) : chrono arrêté. À encaisser ou annuler.' % ct)
                    journal(p, 'Pause automatique', 'heure de fermeture %s' % ct, by='Auto')
            changed = True
    la = int(st.get('long_alert') or 0) * 3600000
    if la:
        for p in STATE['postes']:
            if p['status'] == 'running' and elapsed(p, t) >= la:
                f = FLAGS.setdefault(('long', p['id']), {})
                if f.get('start') != p['start']:
                    f['start'] = p['start']
                    alert(p, 'Session très longue (%s) : vérifie que quelqu\'un joue vraiment.' % fmt_min(elapsed(p, t)))
                    journal(p, 'Alerte', 'session de plus de %s' % fmt_min(la), by='Auto')
                    changed = True
    return changed


def check_fraud(p, in_game, L, t):
    """Repère les situations louches. Une alerte par situation."""
    f = FLAGS.setdefault(p['id'], {})
    key = (p['status'], p['start'], p['acc'], p['autop'])
    if f.get('key') != key:
        f.clear()
        f['key'] = key
    changed = False
    # pause demandée à la caisse mais le jeu reste ouvert trop longtemps
    limit_ms = int(STATE['settings'].get('pause_alert') or 10) * 60000
    if p['status'] == 'paused' and not p['autop'] and not p['cut'] and in_game:
        f.setdefault('pg', t)
        if t - f['pg'] >= limit_ms and not f.get('pg_done'):
            f['pg_done'] = True
            alert(p, 'Pause de plus de %s avec le jeu ouvert (%s) : vérifie qu\'on ne joue pas.' % (fmt_min(t - f['pg']), L.get('app')))
            journal(p, 'Alerte', 'pause de plus de %s, jeu ouvert' % fmt_min(t - f['pg']), by='Auto')
            changed = True
    else:
        f.pop('pg', None)
    # jeu en cours sur un poste libre (si le démarrage auto est désactivé)
    if p['status'] == 'idle' and in_game and not detects_game(p):
        f.setdefault('ig', t)
        if t - f['ig'] >= PAUSE_GAME_ALERT_MS and not f.get('ig_done'):
            f['ig_done'] = True
            alert(p, 'On joue (%s) sur un poste LIBRE, sans chrono.' % L.get('app'))
            journal(p, 'Alerte', 'jeu sur un poste libre', by='Auto')
            changed = True
    else:
        f.pop('ig', None)
    # jeu resté ouvert après l'encaissement (nouveau client sans chrono ?)
    if p['status'] == 'idle' and p.get('block_app') and in_game:
        lim = int(STATE['settings'].get('pause_alert') or 10) * 60000
        if f.get('bk_for') != p.get('block_since'):
            f['bk_for'] = p.get('block_since')
            f['bk_next'] = lim
        since = t - (p.get('block_since') or t)
        if since >= f['bk_next']:
            f['bk_next'] = since + 1800000   # puis toutes les 30 min
            alert(p, 'Jeu resté ouvert (%s) depuis %s après l\'encaissement, sans chrono : si un nouveau client joue, appuie sur « Démarrer ».'
                  % (L.get('app'), fmt_min(since)))
            journal(p, 'Alerte', 'jeu resté ouvert après encaissement (%s)' % fmt_min(since), by='Auto')
            changed = True
    # partie terminée mais pas encaissée
    if p['status'] == 'paused' and p['autop'] and not in_game:
        f.setdefault('np', t)
        if t - f['np'] >= UNPAID_ALERT_MS and not f.get('np_done'):
            f['np_done'] = True
            alert(p, 'Partie terminée depuis %s mais PAS ENCAISSÉE (%s).' % (fmt_min(t - f['np']), money(amount_cents(p, p['acc']))))
            journal(p, 'Alerte', 'partie terminée non encaissée', by='Auto')
            changed = True
    return changed


# ---------------------------------------------------------------- prises
def http_json(url, timeout=2.0):
    with urllib.request.urlopen(url, timeout=timeout) as r:
        return json.loads(r.read().decode('utf-8'))


def shelly_get(ip):
    if GEN.get(ip) != 1:
        try:
            d = http_json('http://%s/rpc/Switch.GetStatus?id=0' % ip)
            GEN[ip] = 2
            return bool(d.get('output')), float(d.get('apower') or 0)
        except urllib.error.HTTPError as e:
            if e.code != 404:
                raise
            GEN[ip] = 1
    d = http_json('http://%s/status' % ip)          # anciennes Shelly (Gen1)
    meters = d.get('meters') or [{}]
    return bool(d['relays'][0]['ison']), float(meters[0].get('power') or 0)


def shelly_set(ip, on):
    if ip not in GEN:
        shelly_get(ip)
    if GEN.get(ip) == 1:
        http_json('http://%s/relay/0?turn=%s' % (ip, 'on' if on else 'off'))
    else:
        http_json('http://%s/rpc/Switch.Set?id=0&on=%s' % (ip, 'true' if on else 'false'))


def plug_read(pid, plug):
    try:
        if plug['type'] == 'simu-measure':
            return {'online': True, 'on': True, 'watts': 185.0 if SIMUC.get(pid) else 46.0, 'err': ''}
        if plug['type'] == 'simu':
            on = SIMU.get(pid, False)
            return {'online': True, 'on': on, 'watts': 72.0 if on else 0.4, 'err': ''}
        if plug_base(plug) == 'shelly':
            if not plug.get('ip'):
                return {'online': False, 'on': False, 'watts': 0, 'err': 'Adresse IP manquante'}
            on, w = shelly_get(plug['ip'].strip())
            return {'online': True, 'on': on, 'watts': w, 'err': ''}
    except Exception as e:
        return {'online': False, 'on': False, 'watts': 0, 'err': str(e)[:120]}
    return None


def plug_write(pid, plug, on):
    try:
        if plug['type'] == 'simu':
            SIMU[pid] = on
        elif plug_base(plug) == 'shelly' and plug.get('ip'):
            shelly_set(plug['ip'].strip(), on)
    except Exception as e:
        log_err('Prise poste %s injoignable : %s' % (pid, e))


def command(p, on):
    """Envoie l'ordre à la prise sans bloquer l'appli."""
    if not screen_plug(p):  # pas de prise, ou prise de mesure : on ne coupe jamais
        return
    LAST_CMD[p['id']] = time.time()
    POOL.submit(plug_write, p['id'], dict(p['plug']), on)


def wanted_on(p):
    return p['status'] in ('running', 'armed') or (p['status'] == 'paused' and p['autop'] and not p['cut'])


def watchdog():
    """Toutes les 2 s : coupe quand le temps est fini, lit les prises, empêche la triche."""
    while True:
        try:
            t = now_ms()
            with LOCK:
                changed = False
                grace = int(STATE['settings'].get('grace') or 0) * 60000
                for p in STATE['postes']:
                    if (screen_plug(p) and p['status'] == 'running'
                            and p['limit'] and elapsed(p, t) >= p['limit'] + grace):
                        p['acc'] = elapsed(p, t)
                        p['status'] = 'paused'
                        p['cut'] = True
                        p['autop'] = False
                        alert(p, 'Temps fini : écran coupé automatiquement.')
                        journal(p, 'Écran coupé', 'temps payé fini', by='Auto')
                        command(p, False)
                        changed = True
                if changed:
                    save()
                jobs = [(p['id'], dict(p['plug'])) for p in STATE['postes'] if p['plug']['type'] != 'none']
            results = list(POOL.map(lambda j: (j[0], plug_read(j[0], j[1])), jobs))
            with LOCK:
                changed = False
                for pid, r in results:
                    p = find(pid)
                    if not p or r is None:
                        continue
                    r['ts'] = now_ms()
                    LIVE[pid] = r
                    if not r['online']:
                        continue
                    if is_measure(p):
                        # la prise de mesure doit TOUJOURS laisser passer le courant
                        if not r['on'] and time.time() - LAST_CMD.get(pid, 0) > 6:
                            LAST_CMD[pid] = time.time()
                            POOL.submit(plug_write, pid, dict(p['plug']), True)
                            alert(p, 'La prise de mesure était éteinte : rallumée.')
                            changed = True
                        continue
                    want = wanted_on(p)
                    if r['on'] != want and time.time() - LAST_CMD.get(pid, 0) > 6:
                        if r['on'] and not want:
                            alert(p, "Écran allumé sans passer par l'appli : recoupé.")
                            changed = True
                        command(p, want)
                for pid in list(LIVE):
                    if not find(pid) or find(pid)['plug']['type'] == 'none':
                        LIVE.pop(pid, None)
                if changed:
                    save()
        except Exception as e:
            log_err('Erreur surveillance prises : %s' % e)
        time.sleep(POLL_SECONDS)


def console_watch():
    """Toutes les 3 s : demande à chaque console le jeu en cours."""
    while True:
        try:
            res = console_poll()
            with LOCK:
                LIVEC.clear()
                LIVEC.update(res)
                t = now_ms()
                changed = apply_game_rules(t)
                changed = closing_and_long(t) or changed
                changed = auto_checkout(t) or changed
                STATE['last_seen'] = t
                if changed or t - LAST_BEAT[0] > 60000:
                    LAST_BEAT[0] = t
                    save()
        except Exception as e:
            log_err('Erreur surveillance consoles : %s' % e)
        time.sleep(CONSOLE_POLL_SECONDS)


# ---------------------------------------------------------------- actions
def do_action(body):
    pid = int(body.get('id', 0))
    a = body.get('a')
    m = int(body.get('m') or 0)
    p = find(pid)
    if not p:
        return 'Poste introuvable'
    if needs_operator() and not who():
        return "Personne n'est connecté à la caisse. Appuie sur 👤 en haut et entre ton code."
    t = now_ms()
    lim = (' · forfait %s' % fmt_min(m * 60000)) if m else ' · libre'
    if a == 'start' and p['status'] == 'idle':
        GAMEWATCH.pop(pid, None)
        if detects_game(p):  # on attend que le joueur lance un jeu
            p.update(status='armed', acc=0, seg=0, start=t, limit=0, pending=m * 60000,
                     cut=False, autop=False, auto=False, game='')
            journal(p, 'Préparé', 'attente du jeu' + lim)
        else:
            p.update(status='running', acc=0, seg=t, start=t, limit=m * 60000 if m else 0,
                     cut=False, autop=False, auto=False, game='')
            journal(p, 'Démarré', lim.strip(' ·'))
        command(p, True)
    elif a == 'startnow' and p['status'] == 'armed':
        p.update(status='running', acc=0, seg=t, start=t, limit=p['pending'] or 0, pending=0)
        journal(p, 'Démarré maintenant')
        command(p, True)
    elif a == 'pause' and p['status'] == 'running':
        p['acc'] = elapsed(p, t)
        p['status'] = 'paused'
        p['autop'] = False
        journal(p, 'Pause', 'à %s' % fmt_min(p['acc']))
        command(p, False)
    elif a == 'resume' and p['status'] == 'paused':
        p.update(status='running', seg=t, cut=False, autop=False)
        journal(p, 'Reprise')
        command(p, True)
    elif a == 'add' and p['status'] in ('running', 'paused'):
        base = p['limit'] or int(math.ceil(elapsed(p, t) / 60000.0)) * 60000
        p['limit'] = base + m * 60000
        journal(p, 'Temps ajouté', '+%s' % fmt_min(m * 60000))
        if p['cut']:
            p.update(status='running', seg=t, cut=False, autop=False)
            command(p, True)
    elif a == 'add' and p['status'] == 'armed':
        p['pending'] = (p['pending'] or 0) + m * 60000
        journal(p, 'Temps ajouté', '+%s' % fmt_min(m * 60000))
    elif a in ('paydue', 'dropdue'):
        i = int(body.get('i') or 0)
        due = p.get('due') or []
        if not 0 <= i < len(due):
            return 'Partie introuvable'
        d = due[i]
        if a == 'dropdue' and needs_operator() and who() != 'Admin':
            return "Seul l'admin peut annuler une partie à encaisser."
        e = {'pid': p['id'], 'poste': p['name'], 'start': d['start'], 'end': d['end'], 'ms': d['ms'],
             'amount': d['amount'] if a == 'paydue' else 0, 'calc': d['amount'],
             'game': d.get('game', ''), 'by': who(), 'cat': d.get('cat'), 'free': d.get('free', 0)}
        if a == 'dropdue':
            e['cancelled'] = True
            journal(p, 'ANNULÉ', 'partie d\'avant, valeur %s' % money(d['amount']))
            e['uid'] = event('annule', p, 0, d['amount'], d['ms'], 'partie d\'avant')
        else:
            journal(p, 'Encaissé', '%s pour %s (partie d\'avant)' % (money(d['amount']), fmt_min(d['ms'])))
            e['uid'] = event('encaisse', p, d['amount'], d['amount'], d['ms'], 'partie d\'avant')
        STATE['history'].insert(0, e)
        del due[i]
    elif a in ('checkout', 'cancel') and p['status'] != 'idle':
        ms = elapsed(p, t)
        calc = amount_cents(p, ms)
        if a == 'checkout' and p['status'] != 'armed':
            amt = body.get('amount')
            cents = int(amt) if isinstance(amt, (int, float)) and amt >= 0 else calc
            if cents != calc and needs_operator() and who() != 'Admin':
                return "Seul l'admin peut changer le montant."
            STATE['history'].insert(0, {'pid': p['id'], 'poste': p['name'], 'start': p['start'],
                                        'end': t, 'ms': ms, 'amount': cents, 'calc': calc,
                                        'game': p.get('game', ''), 'by': who(),
                                        'cat': tariff_price(p)[1], 'free': free_ms(p),
                                        'uid': event('encaisse', p, cents, calc, ms, p.get('game', ''))})
            journal(p, 'Encaissé', '%s pour %s' % (money(cents), fmt_min(ms)) +
                    (' (calcul : %s)' % money(calc) if cents != calc else ''))
            if cents < calc:
                alert(p, 'Remise : encaissé %s au lieu de %s.' % (money(cents), money(calc)))
        elif a == 'cancel' and p['status'] in ('running', 'paused') and ms >= 60000:
            # une session annulée est gardée dans l'historique pour le contrôle
            STATE['history'].insert(0, {'pid': p['id'], 'poste': p['name'], 'start': p['start'],
                                        'end': t, 'ms': ms, 'amount': 0, 'calc': calc,
                                        'game': p.get('game', ''), 'cancelled': True, 'by': who(),
                                        'uid': event('annule', p, 0, calc, ms, p.get('game', ''))})
            alert(p, 'Session annulée sans encaisser (%d min, valeur %s).' % (ms // 60000, money(calc)))
            journal(p, 'ANNULÉ', '%s de jeu, valeur %s' % (fmt_min(ms), money(calc)))
        elif a == 'cancel':
            journal(p, 'Annulé', 'moins d\'1 min' if p['status'] != 'armed' else 'avant le jeu')
        L = LIVEC.get(p['id']) or {}
        open_app = L.get('app') if (L.get('online') and L.get('power') == 'on') else ''
        reset(p)
        if open_app and can_see_game(p):
            # le jeu est encore ouvert sur la console : ne pas relancer le chrono tout seul
            p['block_app'] = open_app
            p['block_since'] = t
        command(p, False)
    else:
        return 'Action impossible dans cet état'
    save()
    return None


def do_settings(body):
    st = STATE['settings']
    lk = locked_msg()
    if lk:
        return lk
    if st.get('owner_hash') and not owner_ok(body.get('owner_code')):
        bad_code('réglages')
        return 'Code admin incorrect.'
    good_code()
    s = body.get('settings', {})
    if body.get('new_owner_code'):
        if len(str(body['new_owner_code']).strip()) < 4:
            return 'Le code admin doit avoir au moins 4 chiffres.'
        st['owner_hash'] = pin_hash(body['new_owner_code'])
    if isinstance(body.get('employees'), list):
        old = {e['name']: e['pin_hash'] for e in st.get('employees', [])}
        emps = []
        for e in body['employees']:
            name = str(e.get('name') or '').strip()[:20]
            if not name or name.lower() in ('patron', 'admin'):
                continue
            pin = str(e.get('pin') or '').strip()
            if pin and len(pin) < 4:
                return 'Le code de %s doit avoir au moins 4 chiffres.' % name
            h = pin_hash(pin) if pin else old.get(name)
            if not h:
                return 'Donne un code à %s.' % name
            emps.append({'name': name, 'pin_hash': h})
        st['employees'] = emps
    if isinstance(body.get('brand'), dict):   # personnalisation : nom et logo de la salle (version vendue)
        b = body['brand']
        st['brand_name'] = re.sub(r'\s+', ' ', str(b.get('name') or '')).strip()[:40]
        logo = str(b.get('logo') or '')
        if logo == '__keep__':
            logo = st.get('brand_logo') or ''
        if logo and not re.match(r'^data:image/(png|jpeg|webp);base64,[A-Za-z0-9+/=]+$', logo):
            return 'Logo refusé : choisis une image PNG, JPG ou WEBP.'
        if len(logo) > 400000:
            return 'Logo trop lourd : choisis une image plus petite.'
        st['brand_logo'] = logo
    if s.get('decimals') in (0, 2):
        st['decimals'] = s['decimals']
    for k in ('price', 'grace', 'threshold', 'game_grace', 'pause_alert', 'overflow_max', 'overflow_fee', 'watt_game', 'watt_confirm', 'auto_checkout'):
        if isinstance(s.get(k), (int, float)) and s[k] >= 0:
            st[k] = int(s[k])
    st['game_grace'] = min(600, max(5, st.get('game_grace') or 60))
    st['auto_checkout'] = min(60, max(0, int(st.get('auto_checkout') or 0)))
    st['pause_alert'] = min(120, max(2, st.get('pause_alert') or 10))
    st['watt_confirm'] = min(300, max(5, st.get('watt_confirm') or 30))
    st['overflow_max'] = min(int(st.get('rounding') or 15) - 1, max(0, st.get('overflow_max') or 0))
    if s.get('currency'):
        st['currency'] = str(s['currency'])[:5]
    if 'close_time' in s:
        ct = str(s.get('close_time') or '').strip()
        st['close_time'] = ct if re.match(r'^([01]\d|2[0-3]):[0-5]\d$', ct) else ''
    if isinstance(s.get('long_alert'), (int, float)) and 0 <= s['long_alert'] <= 24:
        st['long_alert'] = int(s['long_alert'])
    if str(s.get('rounding')) in ('1', '5', '15', '30', '60'):
        st['rounding'] = str(s['rounding'])
    for q in body.get('postes', []):
        p = find(int(q.get('id', 0)))
        if not p:
            continue
        if q.get('name'):
            p['name'] = str(q['name'])[:30]
        pr = q.get('price')
        p['price'] = int(pr) if isinstance(pr, (int, float)) and pr >= 0 else None
        typ = q.get('plugType') if q.get('plugType') in ('none', 'shelly', 'simu', 'shelly-measure', 'simu-measure') else 'none'
        newplug = {'type': typ, 'ip': str(q.get('plugIp') or '').strip()}
        if newplug != p['plug']:
            p['plug'] = newplug
            LAST_CMD.pop(p['id'], None)
            LIVE.pop(p['id'], None)
        ct = q.get('consoleType') if q.get('consoleType') in ('none', 'ps4', 'ps5', 'simu') else 'none'
        newc = {'type': ct, 'ip': str(q.get('consoleIp') or '').strip(), 'auto': bool(q.get('consoleAuto', True))}
        if newc != p['console']:
            p['console'] = newc
            LIVEC.pop(p['id'], None)
            GAMEWATCH.pop(p['id'], None)
            if p['status'] == 'armed' and not detects_game(p):
                p.update(status='running', seg=now_ms(), limit=p['pending'] or 0, pending=0)
    if isinstance(body.get('tariffs'), dict):
        tt, err = clean_tariffs(body['tariffs'], STATE['postes'])
        if err:
            return err
        tt['version'] = now_ms()
        tt['by'] = 'Admin (PC)'
        STATE['tariffs'] = tt
        journal('Tarifs', 'Tarifs modifiés', 'sur le PC', by='Admin')
    n = int(body.get('count') or len(STATE['postes']))
    n = max(1, min(40, n))
    while len(STATE['postes']) < n:
        np_ = new_poste(max([x['id'] for x in STATE['postes']] + [0]) + 1)
        STATE['postes'].append(np_)
        STATE['tariffs']['postes'].setdefault(str(np_['id']), STATE['tariffs']['categories'][0]['id'])
    while len(STATE['postes']) > n and STATE['postes'][-1]['status'] == 'idle':
        STATE['postes'].pop()
    journal('Réglages', 'Comptes / réglages modifiés', dev_name(), by='Admin')
    event('reglages', detail='réglages / comptes / tarifs modifiés sur ' + dev_name(), by='Admin')
    save()
    return None


def do_login(body):
    name = str(body.get('name') or '').strip()
    pin = body.get('pin')
    st = STATE['settings']
    lk = locked_msg()
    if lk:
        return lk
    if name in ('Admin', 'Patron'):
        name = 'Admin'
        ok = owner_ok(pin)
    else:
        ok = False
        for e in st.get('employees', []):
            if e['name'] == name and pin_ok(pin, e['pin_hash']):
                ok = True
                if not e['pin_hash'].startswith('pbkdf2$'):
                    e['pin_hash'] = pin_hash(pin)
    if not ok:
        bad_code('connexion de %s' % (name or '?'))
        return 'Code incorrect.'
    good_code()
    prev = who()
    if prev and prev != name:
        journal('Caisse', 'Quitte la caisse', '', by=prev)
    t = now_ms()
    SESS[cur_dev()] = {'name': name, 'since': t, 'last': t}
    STATE['operator'] = {'name': name, 'since': t, 'dev': dev_name()}
    journal('Caisse', 'Prend la caisse', dev_name(), by=name)
    event('connexion', detail=dev_name(), by=name)
    save()
    return None


# ---------------------------------------------------------------- suivi à distance
def cloud_conf():
    try:
        with open(CLOUD_FILE, encoding='utf-8') as f:
            c = json.load(f)
        if c.get('url') and c.get('key') and c.get('token'):
            return c
    except Exception:
        pass
    return None


def snapshot():
    days = []
    for i, d in enumerate(STATE['days']):
        days.append(d if i < 7 else {k: v for k, v in d.items() if k != 'entries'})
    return {'now': now_ms(), 'settings': public_settings(), 'postes': STATE['postes'],
            'livec': {str(k): v for k, v in LIVEC.items()}, 'history': STATE['history'],
            'alerts': STATE['alerts'][:15], 'days': days, 'journal': STATE['journal'][:300],
            'detected': STATE['detected'], 'pausedSeen': STATE['paused_seen'], 'operator': STATE['operator'],
            'diag': diag_short(), 'tariffs': STATE['tariffs']}


def cloud_push(conf, data, tariffs=None):
    payload = {'p_token': conf['token'], 'p_data': data}
    if tariffs is not None:
        payload['p_config'] = tariffs
    body = json.dumps(payload, ensure_ascii=False).encode('utf-8')
    req = urllib.request.Request(conf['url'].rstrip('/') + '/rest/v1/rpc/push_state', data=body,
                                 headers={'Content-Type': 'application/json', 'apikey': conf['key'],
                                          'Authorization': 'Bearer ' + conf['key']})
    with urllib.request.urlopen(req, timeout=8) as r:
        raw = r.read()
    try:
        return json.loads(raw.decode('utf-8'))
    except Exception:
        return None


def send_events(conf):
    """Envoie le journal sécurisé (ajout seul sur Supabase)."""
    with LOCK:
        batch = json.loads(json.dumps(STATE.get('outbox', [])[:300]))
    if not batch:
        return
    body = json.dumps({'p_token': conf['token'], 'p_events': batch}, ensure_ascii=False).encode('utf-8')
    req = urllib.request.Request(conf['url'].rstrip('/') + '/rest/v1/rpc/log_events', data=body,
                                 headers={'Content-Type': 'application/json', 'apikey': conf['key'],
                                          'Authorization': 'Bearer ' + conf['key']})
    with urllib.request.urlopen(req, timeout=8) as r:
        r.read()
    sent = {e['uid'] for e in batch}
    with LOCK:
        STATE['outbox'] = [e for e in STATE.get('outbox', []) if e['uid'] not in sent]
        save()


def apply_remote_tariffs(resp):
    """Tarifs changés depuis la page de suivi : on les applique s'ils sont plus récents."""
    if not isinstance(resp, dict):
        return
    cfg = resp.get('config')
    if not isinstance(cfg, dict):
        return
    try:
        ver = int(cfg.get('version') or 0)
    except (TypeError, ValueError):
        return
    with LOCK:
        if ver <= int(STATE['tariffs'].get('version') or 0):
            return
        tt, err = clean_tariffs(cfg, STATE['postes'])
        if err:
            log_err('Tarifs à distance refusés : %s' % err)
            return
        tt['version'] = ver
        tt['by'] = str(cfg.get('by') or 'à distance')[:40]
        STATE['tariffs'] = tt
        alert('Tarifs', 'Tarifs modifiés à distance par %s.' % tt['by'])
        journal('Tarifs', 'Tarifs modifiés', 'à distance par %s' % tt['by'], by=tt['by'])
        event('reglages', detail='tarifs modifiés à distance', by=tt['by'])
        save()


def cloud_watch():
    """Toutes les 10 s : envoie l'état de la salle pour le suivi à distance."""
    while True:
        conf = cloud_conf()
        CLOUD['enabled'] = bool(conf)
        if conf:
            try:
                with LOCK:
                    data = json.loads(json.dumps(snapshot()))
                    tariffs = json.loads(json.dumps(STATE['tariffs']))
                try:
                    apply_remote_tariffs(cloud_push(conf, data, tariffs))
                except urllib.error.HTTPError as he:
                    if he.code not in (400, 404):
                        raise
                    cloud_push(conf, data)   # base pas encore mise à jour : envoi simple
                send_events(conf)
                CLOUD.update(ok=True, ts=now_ms(), err='')
            except Exception as e:
                if CLOUD.get('ok', True):
                    log_err('Suivi à distance : %s' % e)
                CLOUD.update(ok=False, err=str(e)[:120])
        time.sleep(CLOUD_SECONDS)


# ---------------------------------------------------------------- mises à jour automatiques (.exe)
UPDATE_REPO = 'drbelilita-coder/gamershood'
UPDATE_ASSET = 'Gamershood-Setup.exe'
UPDATE_SECONDS = 3600
UPDATE = {'latest': '', 'state': '', 'err': '', 'ts': 0}


def newer(tag, cur=APP_VERSION):
    tag = (tag or '').strip().lstrip('v')
    return bool(re.match(r'^\d{4}-\d{2}-\d{2}[a-z]*$', tag)) and tag > cur


def salle_busy():
    """On n'installe jamais une mise à jour pendant qu'un chrono tourne ou attend un jeu."""
    with LOCK:
        return any(p['status'] in ('running', 'armed') for p in STATE['postes'])


def update_check():
    req = urllib.request.Request('https://api.github.com/repos/%s/releases/latest' % UPDATE_REPO,
                                 headers={'User-Agent': 'Gamershood/' + APP_VERSION,
                                          'Accept': 'application/vnd.github+json'})
    with urllib.request.urlopen(req, timeout=20) as r:
        rel = json.loads(r.read().decode('utf-8'))
    tag = (rel.get('tag_name') or '').lstrip('v')
    UPDATE.update(latest=tag, ts=now_ms(), err='')
    if not newer(tag):
        UPDATE['state'] = 'à jour'
        return None
    asset = next((a for a in rel.get('assets') or [] if a.get('name') == UPDATE_ASSET), None)
    if not asset:
        UPDATE['state'] = 'nouvelle version sans installateur'
        return None
    return tag, asset


def update_download(tag, asset):
    folder = os.path.join(BASE, 'mises-a-jour')
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, 'Gamershood-Setup-%s.exe' % tag)
    size = int(asset.get('size') or 0)
    if not (os.path.exists(path) and os.path.getsize(path) == size):
        req = urllib.request.Request(asset['browser_download_url'], headers={'User-Agent': 'Gamershood/' + APP_VERSION})
        h, tmp = hashlib.sha256(), path + '.part'
        with urllib.request.urlopen(req, timeout=60) as r, open(tmp, 'wb') as f:
            while True:
                b = r.read(65536)
                if not b:
                    break
                h.update(b)
                f.write(b)
        if os.path.getsize(tmp) != size:
            os.remove(tmp)
            raise ValueError('téléchargement incomplet')
        dig = (asset.get('digest') or '').lower()
        if dig.startswith('sha256:') and dig[7:] != h.hexdigest():
            os.remove(tmp)
            raise ValueError('fichier de mise à jour abîmé (empreinte différente)')
        os.replace(tmp, path)
    for old in os.listdir(folder):   # on garde seulement le dernier installateur
        if old != os.path.basename(path):
            try:
                os.remove(os.path.join(folder, old))
            except OSError:
                pass
    return path


def update_install(path, tag):
    import subprocess
    with LOCK:
        journal('Appli', 'Mise à jour', '%s → %s' % (APP_VERSION, tag), by='Auto')
        save()
    # l'installateur arrête ce programme (/api/quit), remplace les fichiers, puis le relance
    subprocess.Popen([path, '/VERYSILENT', '/SUPPRESSMSGBOXES', '/NORESTART', '/UPDATE=1'],
                     close_fds=True, creationflags=0x00000008 | 0x00000200)


def update_watch():
    if not FROZEN or os.name != 'nt' or os.environ.get('SALLE_NO_UPDATE'):
        return
    time.sleep(90)
    while True:
        try:
            got = update_check()
            if got:
                tag, asset = got
                UPDATE['state'] = 'téléchargement %s' % tag
                path = update_download(tag, asset)
                UPDATE['state'] = 'prête : %s (attend que tous les postes soient libres)' % tag
                while salle_busy():
                    time.sleep(60)
                UPDATE['state'] = 'installation %s' % tag
                update_install(path, tag)
                time.sleep(600)   # le programme va être arrêté par l'installateur
                continue
        except Exception as e:
            UPDATE.update(err=str(e)[:150], ts=now_ms())
            log_err('Mise à jour : %s' % e)
        time.sleep(UPDATE_SECONDS)


# ---------------------------------------------------------------- rapport de test
def diag_short():
    return {'version': APP_VERSION, 'update': UPDATE, 'raw': {ip: r for ip, r in list(LASTRAW.items())[:12]},
            'errors': list(ERRORS)[:10], 'live': {str(k): v for k, v in LIVE.items()}}


def diagnostic_text():
    t = now_ms()
    L = []
    w = L.append
    w('=== RAPPORT DE TEST - Salle PlayStation ===')
    w('Date : %s · version appli %s%s' % (time.strftime('%d/%m/%Y %H:%M:%S'), APP_VERSION, ' (.exe)' if FROZEN else ''))
    w('Mises à jour : %s %s %s' % (UPDATE.get('state') or '-', ('· dernière ' + UPDATE['latest']) if UPDATE.get('latest') else '',
                                    ('· erreur ' + UPDATE['err']) if UPDATE.get('err') else ''))
    w('PC : %s · Python %s · IP %s · port %d' % (platform.platform(), sys.version.split()[0], local_ip(), PORT))
    w('Suivi à distance : %s' % ('activé, ' + ('OK' if CLOUD.get('ok') else 'ERREUR ' + CLOUD.get('err', '')) if CLOUD.get('enabled') else 'non configuré'))
    st = public_settings()
    w('Réglages : prix %s/15min · arrondi %s min · dépassement %s min = %s · seuil PS5 %s W pendant %s s · pause jeu auto %s s' % (
        money(st['price'] // 4), st['rounding'], st.get('overflow_max'), money(st.get('overflow_fee') or 0),
        st.get('watt_game'), st.get('watt_confirm'), st.get('game_grace')))
    w('Comptes : admin %s · employés : %s · à la caisse : %s' % ('oui' if st['locked'] else 'NON', ', '.join(st['employees']) or 'aucun', who() or 'personne'))
    w('')
    w('--- POSTES ---')
    for p in STATE['postes']:
        c, pl = p['console'], p['plug']
        w('%s | console %s %s auto=%s | prise %s %s | état %s %s' % (
            p['name'], c['type'], c.get('ip') or '-', 'oui' if c.get('auto') else 'non', pl['type'], pl.get('ip') or '-',
            p['status'], fmt_min(elapsed(p, t)) if p['status'] != 'idle' else ''))
        lc = LIVEC.get(p['id'])
        if lc:
            w('    console vue : ' + json.dumps({k: v for k, v in lc.items() if k != 'ts'}, ensure_ascii=False))
        lp = LIVE.get(p['id'])
        if lp:
            w('    prise vue   : ' + json.dumps({k: v for k, v in lp.items() if k != 'ts'}, ensure_ascii=False))
        d = STATE['detected'].get(str(p['id']))
        if d:
            w('    jeu vu aujourd\'hui %s · payé %s · pauses %s' % (fmt_min(d), fmt_min(billed_ms_today(p)), fmt_min(STATE['paused_seen'].get(str(p['id']), 0))))
    w('')
    w('--- RECHERCHE DES CONSOLES SUR LE RÉSEAU (3 s) ---')
    try:
        found = discover()
        if not found:
            w('Aucune console n\'a répondu.')
        for c in found:
            w('%s · %s · IP %s · %s%s' % (c['name'] or '?', c['type'], c['ip'], c['power'], (' · ' + c['app']) if c['app'] else ''))
    except Exception as e:
        w('Erreur recherche : %s' % e)
    w('')
    w('--- DERNIÈRES RÉPONSES BRUTES DES CONSOLES ---')
    for ip, r in LASTRAW.items():
        w('[%s] il y a %d s :' % (ip, max(0, (t - r['ts']) // 1000)))
        w('    ' + r['text'].replace('\n', ' | '))
    if not LASTRAW:
        w('(aucune)')
    w('')
    w('--- ERREURS RÉCENTES ---')
    w('\n'.join(ERRORS) if ERRORS else '(aucune)')
    w('')
    w('--- JOURNAL (30 dernières lignes) ---')
    for j in STATE['journal'][:30]:
        w('%s · %s · %s · %s %s' % (time.strftime('%H:%M:%S', time.localtime(j['ts'] / 1000)), j['by'], j['poste'], j['action'], j.get('detail', '')))
    w('=== FIN DU RAPPORT ===')
    return '\n'.join(L)


# ---------------------------------------------------------------- serveur web
class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send(self, code, data, ctype='application/json; charset=utf-8'):
        b = data if isinstance(data, bytes) else json.dumps(data, ensure_ascii=False).encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Cache-Control', 'no-store')
        self.send_header('Content-Length', str(len(b)))
        self.end_headers()
        self.wfile.write(b)

    def gate(self, public=()):
        """Sécurité : réseau local seulement, et appareil autorisé."""
        ip = self.client_address[0]
        CTX.ip, CTX.dev = ip, None
        if not is_lan(ip):
            self.send(403, {'error': 'Accès refusé : réservé au réseau de la salle.'})
            return False
        if is_local(ip):
            CTX.dev = 'local'   # le PC de la salle lui-même
        tok = (self.headers.get('X-Device') or '').strip()
        if tok:
            h = dev_hash(tok)
            with LOCK:
                d = STATE['devices'].get(h)
                if d:
                    CTX.dev = h
                    d['last'] = now_ms()
                    d['ip'] = ip
        if CTX.dev is None and self.path.split('?')[0] not in public:
            self.send(401, {'error': 'Appareil non autorisé.', 'need_device': True,
                            'owner_set': bool(STATE['settings'].get('owner_hash'))})
            return False
        return True

    def do_GET(self):
        if not self.gate(public=('/', '/index.html', '/api/ping', '/api/logo')):
            return
        if self.path.startswith('/api/logo'):
            import base64
            logo = STATE['settings'].get('brand_logo') or ''
            m = re.match(r'^data:(image/[a-z]+);base64,(.*)$', logo)
            if not m:
                return self.send(404, {'error': 'pas de logo'})
            return self.send(200, base64.b64decode(m.group(2)), m.group(1))
        if self.path in ('/', '/index.html'):
            with open(HTML, 'rb') as f:
                return self.send(200, f.read(), 'text/html; charset=utf-8')
        if self.path.startswith('/api/state'):
            with LOCK:
                return self.send(200, {'now': now_ms(), 'settings': public_settings(),
                                       'operator': STATE['operator'], 'journal': STATE['journal'][:150],
                                       'tariffs': STATE['tariffs'],
                                       'detected': STATE['detected'], 'pausedSeen': STATE['paused_seen'],
                                       'needsOperator': needs_operator(),
                                       'postes': STATE['postes'], 'history': STATE['history'],
                                       'alerts': STATE['alerts'], 'days': STATE['days'],
                                       'live': {str(k): v for k, v in LIVE.items()},
                                       'livec': {str(k): v for k, v in LIVEC.items()},
                                       'cloud': CLOUD,
                                       'me': {'name': who(), 'device': dev_name(), 'local': cur_dev() == 'local',
                                              'admin_idle_min': ADMIN_IDLE_MS // 60000},
                                       'devices': [{'id': k[:12], 'name': v.get('name'), 'created': v.get('created'),
                                                    'last': v.get('last'), 'ip': v.get('ip')}
                                                   for k, v in STATE['devices'].items()]})
        if self.path.startswith('/api/diagnostic'):
            return self.send(200, diagnostic_text().encode('utf-8'), 'text/plain; charset=utf-8')
        if self.path.startswith('/api/ping'):
            return self.send(200, {'app': 'salle-ps', 'version': APP_VERSION})
        if self.path.startswith('/api/discover'):
            return self.send(200, {'consoles': discover()})
        self.send(404, {'error': 'introuvable'})

    def do_POST(self):
        if not self.gate(public=('/api/device', '/api/quit')):
            return
        try:
            n = int(self.headers.get('Content-Length') or 0)
            body = json.loads(self.rfile.read(n).decode('utf-8') or '{}')
        except Exception:
            return self.send(400, {'error': 'requête invalide'})
        if self.path == '/api/quit':
            # arrêt demandé par l'installateur (mise à jour) : seulement depuis ce PC
            if self.client_address[0] not in ('127.0.0.1', '::1'):
                return self.send(403, {'error': 'interdit'})
            with LOCK:
                journal('Appli', 'Appli arrêtée pour mise à jour', '', by='Auto')
                event('arret', detail='arrêt pour mise à jour', by='Auto')
                save()
            self.send(200, {'ok': True})
            threading.Thread(target=lambda: (time.sleep(0.3), SERVER and SERVER.shutdown()), daemon=True).start()
            return
        with LOCK:
            if self.path == '/api/device':
                err, tok = do_device(body)
                return self.send(403 if err else 200, {'error': err} if err else {'ok': True, 'token': tok})
            if self.path == '/api/device-revoke':
                err = do_device_revoke(body)
                return self.send(403 if err else 200, {'error': err} if err else {'ok': True})
            touch_session()
            if self.path == '/api/action':
                err = do_action(body)
                return self.send(409 if err else 200, {'error': err} if err else {'ok': True})
            if self.path == '/api/settings':
                err = do_settings(body)
                return self.send(403 if err else 200, {'error': err} if err else {'ok': True})
            if self.path == '/api/check-owner':
                st = STATE['settings']
                lk = locked_msg()
                if lk:
                    return self.send(403, {'error': lk})
                ok = not st.get('owner_hash') or owner_ok(body.get('code'))
                if ok:
                    good_code()
                else:
                    bad_code('ouverture des réglages')
                return self.send(200 if ok else 403, {'ok': True} if ok else {'error': 'Code admin incorrect.'})
            if self.path == '/api/login':
                err = do_login(body)
                return self.send(403 if err else 200, {'error': err} if err else {'ok': True})
            if self.path == '/api/logout':
                nm = who()
                if nm:
                    journal('Caisse', 'Quitte la caisse', dev_name())
                SESS.pop(cur_dev(), None)
                if STATE['operator'].get('name') == nm:
                    STATE['operator'] = {'name': '', 'since': 0}
                save()
                return self.send(200, {'ok': True})
            if self.path == '/api/simu-game':
                pid = int(body.get('id', 0))
                SIMUC[pid] = '' if SIMUC.get(pid) else 'Jeu de test (simulation)'
                return self.send(200, {'ok': True, 'game': SIMUC[pid]})
            if self.path == '/api/close-day':
                if needs_operator() and not who():
                    return self.send(409, {'error': "Personne n'est connecté à la caisse."})
                c = body.get('counted')
                close_day(int(c) if isinstance(c, (int, float)) and c >= 0 else None)
                save()
                return self.send(200, {'ok': True})
            if self.path == '/api/clear-alerts':
                STATE['alerts'] = []
                save()
                return self.send(200, {'ok': True})
        self.send(404, {'error': 'introuvable'})


def local_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(('10.255.255.255', 1))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return '127.0.0.1'


# ---------------------------------------------------------------- appareils autorisés
def do_device(body):
    """Autorise un nouveau téléphone / PC avec le code admin. Renvoie (erreur, jeton)."""
    st = STATE['settings']
    if not st.get('owner_hash'):
        return "Définis d'abord le code admin sur le PC de la salle (⚙️ Réglages).", None
    lk = locked_msg()
    if lk:
        return lk, None
    name = re.sub(r'\s+', ' ', str(body.get('name') or '')).strip()[:30]
    if not name:
        return "Donne un nom à cet appareil (ex : Téléphone de Zaki).", None
    if not owner_ok(body.get('code')):
        bad_code('autorisation d\'un appareil')
        return 'Code admin incorrect.', None
    good_code()
    tok = secrets.token_urlsafe(32)
    t = now_ms()
    STATE['devices'][dev_hash(tok)] = {'name': name, 'created': t, 'last': t, 'ip': getattr(CTX, 'ip', '')}
    CTX.dev = dev_hash(tok)
    alert('Sécurité', 'Nouvel appareil autorisé : « %s ».' % name)
    journal('Sécurité', 'Appareil autorisé', name, by='Admin')
    event('appareil', detail='autorisé : ' + name, by='Admin')
    save()
    return None, tok


def do_device_revoke(body):
    lk = locked_msg()
    if lk:
        return lk
    if not owner_ok(body.get('code')):
        bad_code('retrait d\'un appareil')
        return 'Code admin incorrect.'
    good_code()
    did = str(body.get('id') or '')
    if len(did) < 8:
        return 'Appareil introuvable.'
    for k in [k for k in STATE['devices'] if k.startswith(did)]:
        name = STATE['devices'].pop(k).get('name')
        SESS.pop(k, None)
        journal('Sécurité', 'Appareil retiré', name, by='Admin')
        event('appareil', detail='retiré : %s' % name, by='Admin')
    save()
    return None


# ---------------------------------------------------------------- changement d'heure du PC
def shift_times(delta):
    """L'heure de Windows a bougé de delta ms : on décale les chronos pour compter le temps réel."""
    for p in STATE['postes']:
        if p['status'] == 'running':
            p['seg'] += delta
        if p['status'] in ('running', 'paused', 'armed') and p.get('start'):
            p['start'] += delta
        if p.get('pause_ts'):
            p['pause_ts'] += delta
    GAMEWATCH.clear()
    LAST_POLL.clear()
    OFFLINE_SINCE.clear()
    CLOSED_SINCE.clear()


def clock_watch():
    w0, m0 = time.time(), time.monotonic()
    while True:
        time.sleep(15)
        w, m = time.time(), time.monotonic()
        jump = (w - w0) - (m - m0)
        w0, m0 = w, m
        if abs(jump) >= CLOCK_JUMP_S:
            with LOCK:
                shift_times(int(jump * 1000))
                sens = 'avancée' if jump > 0 else 'reculée'
                txt = "L'heure du PC a été %s de %s. Les chronos sont corrigés (seul le temps réel compte)." % (sens, fmt_min(abs(jump) * 1000))
                alert('Sécurité', txt)
                journal('Sécurité', 'Heure du PC changée', '%s de %s' % (sens, fmt_min(abs(jump) * 1000)), by='Auto')
                save()


# ---------------------------------------------------------------- mode logiciel (Windows)
def setup_log():
    """Sans fenêtre noire (pythonw), les messages vont dans salle_log.txt."""
    if sys.stdout is not None and not APP_MODE:
        return
    try:
        if os.path.exists(LOG_FILE) and os.path.getsize(LOG_FILE) > 1000000:
            os.replace(LOG_FILE, LOG_FILE + '.old')
        f = open(LOG_FILE, 'a', encoding='utf-8', buffering=1)
        f.write('\n--- %s ---\n' % time.strftime('%d/%m/%Y %H:%M:%S'))
        sys.stdout = sys.stderr = f
    except Exception:
        pass


def message_box(text, title='Gamershood'):
    print(text)
    if os.name == 'nt':
        try:
            import ctypes
            ctypes.windll.user32.MessageBoxW(0, text, title, 0x40 | 0x10000)
        except Exception:
            pass


def already_running():
    try:
        with urllib.request.urlopen('http://127.0.0.1:%d/api/ping' % PORT, timeout=2) as r:
            return json.loads(r.read().decode('utf-8')).get('app') == 'salle-ps'
    except Exception:
        return False


def find_browser():
    """Edge (toujours présent sur Windows 10/11), sinon Chrome."""
    cands = []
    if os.name == 'nt':
        try:
            import winreg
            for exe in ('msedge.exe', 'chrome.exe'):
                for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
                    try:
                        k = winreg.OpenKey(hive, 'SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\App Paths\\' + exe)
                        cands.append(winreg.QueryValue(k, None))
                    except OSError:
                        pass
        except Exception:
            pass
        for env in ('ProgramFiles(x86)', 'ProgramFiles', 'LOCALAPPDATA'):
            root = os.environ.get(env)
            if root:
                cands.append(os.path.join(root, 'Microsoft', 'Edge', 'Application', 'msedge.exe'))
                cands.append(os.path.join(root, 'Google', 'Chrome', 'Application', 'chrome.exe'))
    else:
        import shutil
        cands += [shutil.which(x) for x in ('microsoft-edge', 'google-chrome', 'chromium', 'chromium-browser')]
    for c in cands:
        if c and os.path.exists(c.strip('"')):
            return c.strip('"')
    return None


def open_window():
    """Ouvre l'appli dans sa propre fenêtre (sans barre d'adresse), comme un logiciel."""
    url = 'http://127.0.0.1:%d/' % PORT
    b = find_browser()
    if b:
        try:
            import subprocess
            prof = os.path.join(BASE, 'fenetre')
            subprocess.Popen([b, '--app=' + url, '--user-data-dir=' + prof, '--no-first-run',
                              '--no-default-browser-check', '--window-size=1300,880'],
                             close_fds=True)
            return
        except Exception as e:
            log_err('fenêtre : %s' % e)
    import webbrowser
    webbrowser.open(url)


def main():
    if APP_MODE:
        setup_log()
        if already_running():   # déjà lancé : on rouvre juste la fenêtre
            if not NO_WINDOW:
                open_window()
            return
    if not os.path.exists(HTML):
        if APP_MODE:
            return message_box('Fichier index.html introuvable. Réinstalle le logiciel avec Gamershood-Setup.exe.')
        print('!' * 60)
        print("  Fichier index.html introuvable : le programme a été lancé depuis le ZIP.")
        print("  Clic droit sur SallePS.zip > « Extraire tout », puis relance Lancer-Salle-PS.bat")
        print("  depuis le dossier extrait.")
        print('!' * 60)
        input('Appuie sur Entrée pour fermer...')
        return
    t = now_ms()
    last = STATE.get('last_seen') or 0
    if last and t - last > APP_GAP_ALERT_MS:
        running = [p['name'] for p in STATE['postes'] if p['status'] in ('running', 'paused', 'armed')]
        alert('Appli', "L'appli a été ARRÊTÉE de %s à %s (%s)%s." % (
            time.strftime('%H:%M', time.localtime(last / 1000)), time.strftime('%H:%M', time.localtime(t / 1000)),
            fmt_min(t - last), (' – postes en cours : ' + ', '.join(running)) if running else ''))
        journal('Appli', 'Appli arrêtée', '%s sans surveillance' % fmt_min(t - last), by='Auto')
        for p in STATE['postes']:
            if p['status'] == 'running':
                # le temps où l'appli était fermée n'est PAS compté
                p['acc'] = elapsed(p, last)
                p.update(status='paused', autop=False, cut=False)
                alert(p, "Chrono arrêté à %s (heure où l'appli s'est fermée) : %s comptées. À encaisser, reprendre ou annuler."
                      % (time.strftime('%H:%M', time.localtime(last / 1000)), fmt_min(p['acc'])))
                journal(p, 'Pause automatique', "appli fermée à %s" % time.strftime('%H:%M', time.localtime(last / 1000)), by='Auto')
    if last and last - t > CLOCK_JUMP_S * 1000:
        alert('Sécurité', "L'heure du PC est EN ARRIÈRE par rapport à la dernière utilisation (%s) : quelqu'un a peut-être changé l'heure."
              % fmt_min(last - t))
    STATE['operator'] = {'name': '', 'since': 0}   # les connexions ne survivent pas à un redémarrage
    journal('Appli', 'Appli démarrée', 'version %s%s' % (APP_VERSION, ' (.exe)' if FROZEN else ''), by='Auto')
    event('demarrage', detail=('arrêtée %s' % fmt_min(t - last)) if last and t > last else '', by='Auto')
    STATE['last_seen'] = t
    save()
    threading.Thread(target=watchdog, daemon=True).start()
    threading.Thread(target=console_watch, daemon=True).start()
    threading.Thread(target=cloud_watch, daemon=True).start()
    threading.Thread(target=clock_watch, daemon=True).start()
    threading.Thread(target=update_watch, daemon=True).start()
    global SERVER
    try:
        srv = ThreadingHTTPServer(('0.0.0.0', PORT), H)
    except OSError as e:
        msg = ("Impossible de démarrer : le port %d est déjà utilisé (%s).\n"
               "Le programme est peut-être déjà ouvert dans une fenêtre noire : ferme-la puis relance." % (PORT, e))
        if APP_MODE:
            return message_box(msg)
        print(msg)
        return
    SERVER = srv
    if APP_MODE and not NO_WINDOW:
        threading.Timer(0.8, open_window).start()
    ip = local_ip()
    print('=' * 56)
    print('  SALLE PLAYSTATION - application lancée')
    print('  Sur ce PC        : http://localhost:%d' % PORT)
    print('  Sur le téléphone : http://%s:%d' % (ip, PORT))
    print('  (le téléphone doit être sur le même Wi-Fi)')
    print('  Suivi à distance : %s' % ('activé' if cloud_conf() else 'non configuré (cloud.json absent)'))
    print('  Laisse cette fenêtre ouverte. Ctrl+C pour arrêter.')
    print('=' * 56)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print('Arrêt.')


if __name__ == '__main__':
    main()
