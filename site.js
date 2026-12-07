/* Tracker hors de Claude : connexion Google + base Firestore, à la place de window.claude. */
(() => {
  const CFG = window.FIREBASE_CONFIG;
  const V = '11.0.2', G = 'https://www.gstatic.com/firebasejs/' + V + '/';
  window.SITE = true;
  let FB = null, ready = null, me = null, access = null;
  const $ = id => document.getElementById(id);
  const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const codeOf = e => { const c = String((e && e.code) || ''); return c === 'permission-denied' ? 'not_granted' : c.replace(/-/g, '_'); };
  const wrapErr = e => { const x = new Error((e && e.message) || 'erreur'); x.code = codeOf(e); return x; };

  async function load() {
    const [app, auth, fs] = await Promise.all(['firebase-app.js', 'firebase-auth.js', 'firebase-firestore.js'].map(f => import(G + f)));
    const a = app.initializeApp(CFG);
    FB = { auth: auth.getAuth(a), A: auth, db: fs.getFirestore(a), F: fs };
    FB.auth.languageCode = 'fr';
  }

  // écran de connexion, par-dessus la page
  function gate(html) {
    let g = $('site-gate');
    if (!g) { g = document.createElement('div'); g.id = 'site-gate'; document.body.append(g); }
    g.hidden = !html; g.innerHTML = html ? `<div class="sg-box">${html}</div>` : '';
    return g;
  }
  function waitLogin() {
    return new Promise(res => {
      const off = FB.A.onAuthStateChanged(FB.auth, u => {
        if (u) { off(); gate(''); res(u); return; }
        gate(`<h2>Tracker Duel Commander</h2><p>Connecte-toi avec ton compte Google pour voir les stats du groupe et ajouter tes parties.</p><button id="sg-in" class="primary">Se connecter avec Google</button><p class="note" id="sg-err"></p>`);
        $('sg-in').onclick = async () => {
          try { await FB.A.signInWithPopup(FB.auth, new FB.A.GoogleAuthProvider()); }
          catch (e) { $('sg-err').textContent = 'Connexion impossible (' + esc(e.code || e.message) + '). Autorise les fenêtres pop-up pour ce site, puis réessaie.'; }
        };
      });
    });
  }
  async function checkAccess() {
    const ref = FB.F.doc(FB.db, 'config', 'access');
    let s;
    try { s = await FB.F.getDoc(ref); } catch (e) {
      // lecture impossible (réseau, quota du jour) : surtout ne rien réécrire, la fiche existe peut-être
      if (e && e.code === 'permission-denied') return null;
      gate(`<h2>Connexion à la base impossible</h2><p>La base n'a pas répondu (${esc(e && (e.code || e.message) || 'erreur')}). Réessaie dans un moment.</p><button id="sg-retry">Réessayer</button>`);
      $('sg-retry').onclick = () => location.reload();
      return new Promise(() => { });
    }
    if (s.exists()) return s.data();
    // première connexion du propriétaire : seule son adresse peut créer la fiche d'accès (règles de la base) ; jamais d'écrasement
    try { const d = { owner: me.uid, emails: [] }; await FB.F.setDoc(ref, d); return d; } catch (e) { return null; }
  }
  async function start() {
    await load();
    me = await waitLogin();
    access = await checkAccess();
    if (!access) {
      gate(`<h2>Pas encore dans le groupe</h2><p>Tu es connecté avec <b>${esc(me.email)}</b>, mais cette adresse n'a pas encore été ajoutée au tracker.</p><p>Envoie-la au propriétaire du tracker pour qu'il t'ajoute, puis recharge la page.</p><button id="sg-out">Changer de compte</button>`);
      $('sg-out').onclick = () => FB.A.signOut(FB.auth).then(() => location.reload());
      return new Promise(() => { });
    }
    addBar();
    return true;
  }
  function addBar() {
    const b = document.createElement('div'); b.id = 'site-user';
    b.innerHTML = `<span>${esc(me.email)}</span> <button id="sg-out2" class="link">Se déconnecter</button>`;
    document.body.append(b);
    $('sg-out2').onclick = () => FB.A.signOut(FB.auth).then(() => location.reload());
  }

  // la base, avec la même forme que celle de Claude : chaque document est rangé en JSON dans un champ « j »
  const toDoc = d => ({ id: d.id, data: () => { const v = d.data(); try { return v && typeof v.j === 'string' ? JSON.parse(v.j) : v; } catch { return {}; } } });
  const snapOf = s => ({ docs: s.docs.map(toDoc), metadata: { fromCache: s.metadata.fromCache } });
  const refDoc = path => ({
    id: path.split('/').pop(),
    set: async data => { try { await FB.F.setDoc(FB.F.doc(FB.db, path), { j: JSON.stringify(data) }); } catch (e) { throw wrapErr(e); } },
    delete: async () => { try { await FB.F.deleteDoc(FB.F.doc(FB.db, path)); } catch (e) { throw wrapErr(e); } },
  });
  const coll = path => ({
    doc: id => refDoc(path + '/' + id),
    get: async () => { try { return snapOf(await FB.F.getDocs(FB.F.collection(FB.db, path))); } catch (e) { throw wrapErr(e); } },
    onSnapshot: (cb, err) => FB.F.onSnapshot(FB.F.collection(FB.db, path), s => cb(snapOf(s)), e => err && err(wrapErr(e))),
  });
  const db = { collection: coll, doc: refDoc };

  const downloads = { save: async ({ filename, data }) => { const u = URL.createObjectURL(new Blob([data], { type: /\.json$/.test(filename) ? 'application/json' : 'text/csv' })); const a = document.createElement('a'); a.href = u; a.download = filename; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(u), 5000); } };

  window.claude = {
    use: async what => {
      if (what === 'downloads') return downloads;
      if (what === 'assets') return null;
      if (!CFG) return null;
      ready = ready || start();
      await ready;
      if (what === 'db') return db;
      if (what === 'user') return { id: async () => me.uid, isOwner: async () => access.owner === me.uid, canEdit: async () => true };
      return null;
    },
  };

  // ---- gestion des membres (propriétaire) ----
  const okMail = s => /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(s);
  window.siteMembersHtml = () => {
    if (!access) return '';
    const li = (access.emails || []).map(e => `<li>${esc(e)} <button class="link" data-rm="${esc(e)}">Retirer</button></li>`).join('');
    return `<h4 class="sub">Les membres du groupe</h4><p class="note">Seules ces adresses Google peuvent ouvrir le tracker et y ajouter leurs parties. Toi seul peux modifier la page et cette liste.</p>${li ? `<ul class="help">${li}</ul>` : '<p>Personne pour l’instant.</p>'}<div class="row"><input id="mb-mail" type="email" placeholder="adresse Gmail de ton ami" autocomplete="off"><button id="mb-add">Ajouter</button></div><p class="note">Ensuite, envoie-lui le lien du tracker : ${esc(location.origin + location.pathname)}</p>`;
  };
  const refresh = () => document.dispatchEvent(new Event('site-refresh'));
  async function setEmails(fn) {
    const ref = FB.F.doc(FB.db, 'config', 'access');
    await FB.F.updateDoc(ref, { emails: fn });
    access = (await FB.F.getDoc(ref)).data(); refresh();
  }
  document.addEventListener('click', async e => {
    const t = e.target;
    if (t.id === 'mb-add') {
      const v = ($('mb-mail').value || '').trim().toLowerCase();
      if (!okMail(v)) { $('mb-mail').focus(); return; }
      try { await setEmails(FB.F.arrayUnion(v)); } catch (er) { alertBox('Ajout impossible : ' + (er.code || er.message)); }
    }
    if (t.dataset && t.dataset.rm) { try { await setEmails(FB.F.arrayRemove(t.dataset.rm)); } catch (er) { alertBox('Retrait impossible : ' + (er.code || er.message)); } }
    if (t.id === 'x-restore') $('x-restore-f').click();
  });
  const alertBox = m => { const el = $('toast'); if (el) { el.textContent = m; el.classList.add('on'); setTimeout(() => el.classList.remove('on'), 4000); } };

  // ---- restauration d'une sauvegarde (propriétaire) ----
  document.addEventListener('change', async e => {
    if (e.target.id !== 'x-restore-f') return;
    const f = e.target.files && e.target.files[0]; e.target.value = '';
    if (!f) return;
    let o; try { o = JSON.parse(await f.text()); } catch { alertBox('Fichier illisible'); return; }
    if (!o || !o.root || o.tracker !== 'endstep') { alertBox("Ce fichier n'est pas une sauvegarde du tracker"); return; }
    const jobs = [];
    for (const [c, docs] of Object.entries(o.root || {})) for (const [id, v] of Object.entries(docs || {})) jobs.push([c + '/' + id, v]);
    for (const [id, v] of Object.entries(o.registry || {})) jobs.push(['p/' + id, v]);
    for (const [pid, cols] of Object.entries(o.players || {})) for (const [c, docs] of Object.entries(cols || {})) for (const [id, v] of Object.entries(docs || {})) jobs.push(['p/' + pid + '/' + c + '/' + id, v]);
    const st = $('x-restore-st'); let n = 0, bad = 0;
    for (const [p, v] of jobs) { try { await refDoc(p).set(v); } catch { bad++; } n++; if (st) st.textContent = `Restauration : ${n} / ${jobs.length}…`; }
    if (st) st.textContent = bad ? `Restauration terminée, ${bad} élément(s) en erreur.` : `Restauration terminée : ${jobs.length} éléments.`;
  });
  // ---- application installable ----
  if ('serviceWorker' in navigator) navigator.serviceWorker.register('sw.js').catch(() => { });
  let instEv = null;
  const showInst = () => { const b = $('app-inst'); if (b) b.hidden = !instEv; };
  window.addEventListener('beforeinstallprompt', e => { e.preventDefault(); instEv = e; showInst(); });
  window.addEventListener('appinstalled', () => { instEv = null; showInst(); });
  document.addEventListener('site-refresh', showInst); window.addEventListener('hashchange', () => setTimeout(showInst, 300));
  document.addEventListener('click', async e => { if (e.target.id !== 'app-btn' || !instEv) return; instEv.prompt(); try { await instEv.userChoice; } catch { } instEv = null; showInst(); });

  // ---- extension Chrome : elle dépose les parties lues sur endstep, la page les importe toute seule ----
  let extBusy = false;
  window.addEventListener('message', async e => {
    if (e.source !== window || !e.data || e.data.type !== 'ESTRACKER_PAYLOAD' || extBusy || typeof e.data.txt !== 'string' || !e.data.txt.startsWith('ESTRACKER1:')) return;
    extBusy = true;
    try {
      await window.claude.use('db');
      await new Promise(r => setTimeout(r, 1500));
      if (location.hash !== '#importer') location.hash = 'importer';
      const dt = new DataTransfer(); dt.setData('text/plain', e.data.txt);
      document.dispatchEvent(new ClipboardEvent('paste', { clipboardData: dt, bubbles: true, cancelable: true }));
      for (let i = 0; i < 1200; i++) {
        await new Promise(r => setTimeout(r, 250));
        const t = ($('imp-log') && $('imp-log').textContent) || '';
        if (/terminé/.test(t)) { window.postMessage({ type: 'ESTRACKER_OK' }, location.origin); break; }
        if (/arrêté|pas encore|ne peu/.test(t)) break;
      }
    } finally { extBusy = false; }
  });
  window.postMessage({ type: 'ESTRACKER_READY' }, location.origin);
  // l'extension laisse une marque sur la page : on l'affiche dans Importer
  const extMark = () => { const on = document.documentElement.dataset.esext === '1', p = $('ext-ok'); if (p) p.hidden = !on; if (on && $('setup')) $('setup').open = false; };
  setTimeout(extMark, 1500); setTimeout(extMark, 4000); document.addEventListener('site-refresh', extMark); window.addEventListener('hashchange', () => setTimeout(extMark, 300));
})();
