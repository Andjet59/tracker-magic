/* Service worker minimal : rend le tracker installable comme une application. Tout passe par le réseau. */
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('fetch', () => { });
