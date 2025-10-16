#include <bits/stdc++.h>
using namespace std;

using ll = long long;
using i128 = __int128_t;

ll modpow(ll a, long long e, ll mod) {
    ll r = 1 % mod;
    a %= mod;
    while (e > 0) {
        if (e & 1) r = (i128)r * a % mod;
        a = (i128)a * a % mod;
        e >>= 1;
    }
    return r;
}

ll egcd(ll a, ll b, ll &x, ll &y) {
    if (!b) { x = 1; y = 0; return a; }
    ll x1, y1;
    ll g = egcd(b, a % b, x1, y1);
    x = y1;
    y = x1 - (a / b) * y1;
    return g;
}

ll invmod(ll a, ll mod) {
    ll x, y;
    ll g = egcd((a%mod+mod)%mod, mod, x, y);
    if (g != 1) return 0;
    x %= mod;
    if (x < 0) x += mod;
    return x;
}

vector<pair<ll,int>> factor(ll n) {
    vector<pair<ll,int>> res;
    for (ll p = 2; p * p <= n; ++p) {
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; ++e; }
            res.push_back({p, e});
        }
    }
    if (n > 1) res.push_back({n, 1});
    return res;
}

struct PPData {
    ll mod;
    ll p;
    int e;
    vector<int> vcnt;
    vector<int> vpref;
    vector<ll> ut;
    vector<ll> invNoC;
    ll factN;
    ll Mpart;
    ll Minv;
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    freopen("exercise.in", "r", stdin);
    freopen("exercise.out", "w", stdout);

    int N;
    ll M;
    if (!(cin >> N >> M)) return 0;
    ll R = (M - 1);
    auto fac = factor(R);
    vector<PPData> mods;
    mods.reserve(fac.size());
    for (auto [pr, e] : fac) {
        PPData d;
        d.p = pr;
        d.e = e;
        ll mod = 1;
        for (int i = 0; i < e; ++i) mod *= pr;
        d.mod = mod;
        d.vcnt.assign(N + 1, 0);
        d.vpref.assign(N + 1, 0);
        d.ut.assign(N + 1, 0);
        d.invNoC.assign(N + 1, 0);
        d.ut[0] = 1 % mod;
        d.vpref[0] = 0;
        for (int i = 1; i <= N; ++i) {
            int x = i, c = 0;
            while (x % pr == 0) { x /= pr; ++c; }
            d.vcnt[i] = c;
            d.vpref[i] = d.vpref[i - 1] + c;
            d.ut[i] = (i128)d.ut[i - 1] * (x % mod) % mod;
            ll invx = invmod(x % mod, mod);
            d.invNoC[i] = invx;
        }
        d.factN = (i128)d.ut[N] * modpow(pr, d.vpref[N], mod) % mod;
        mods.push_back(move(d));
    }
    vector<int> primes;
    vector<bool> isPrime(N + 1, true);
    if (N >= 2) {
        isPrime[0] = isPrime[1] = false;
        for (int i = 2; i * i <= N; ++i) if (isPrime[i]) for (int j = i * i; j <= N; j += i) isPrime[j] = false;
        for (int i = 2; i <= N; ++i) if (isPrime[i]) primes.push_back(i);
    }
    vector<ll> Mi, invMi;
    Mi.reserve(mods.size());
    invMi.reserve(mods.size());
    for (auto &d : mods) {
        ll Mi_part = R / d.mod;
        Mi.push_back(Mi_part);
        invMi.push_back(invmod(Mi_part % d.mod, d.mod));
    }
    auto CRT = [&](const vector<ll>& r) -> ll {
        ll x = 0;
        for (size_t i = 0; i < mods.size(); ++i) {
            ll mi = Mi[i] % R;
            ll t = (i128)((r[i] % mods[i].mod + mods[i].mod) % mods[i].mod) * invMi[i] % mods[i].mod;
            x = (x + (i128)mi * t % R) % R;
        }
        return x;
    };
    ll ans = 1 % M;
    for (int p : primes) {
        vector<ll> sumE(mods.size(), 0);
        ll m = p;
        int k = 1;
        while (m <= N) {
            int t = N / m;
            for (size_t qi = 0; qi < mods.size(); ++qi) {
                auto &d = mods[qi];
                ll mod = d.mod, pr = d.p;
                int vm = (pr == p ? k : 0);
                ll UD = d.ut[t];
                if (pr != p) UD = (i128)UD * modpow(m % mod, t, mod) % mod;
                int vD = d.vpref[t] + t * vm;
                int vQ = d.vpref[N] - vD;
                ll invUD = invmod(UD, mod);
                ll Q = (i128)d.ut[N] * invUD % mod;
                Q = (i128)Q * modpow(pr, vQ, mod) % mod;
                ll u = UD;
                int v = vD;
                ll invm = 1;
                if (pr != p) invm = invmod(m % mod, mod);
                ll acc = 0;
                for (int j = 0; j <= t; ++j) {
                    ll term = (i128)u * modpow(pr, v, mod) % mod;
                    acc += term;
                    if (acc >= mod) acc -= mod;
                    if (j == t) break;
                    ll nm = ((ll)j * (ll)m) % mod;
                    if (nm < 0) nm += mod;
                    ll num = (nm + mod - 1) % mod;
                    u = (i128)u * num % mod;
                    u = (i128)u * d.invNoC[j + 1] % mod;
                    if (pr != p) u = (i128)u * invm % mod;
                    v -= d.vcnt[j + 1] + vm;
                }
                ll B = (i128)Q * acc % mod;
                ll add = d.factN - B;
                add %= mod; if (add < 0) add += mod;
                sumE[qi] += add;
                if (sumE[qi] >= mod) sumE[qi] -= mod;
            }
            ++k;
            if ((long double)m * p > 1e18) break;
            m *= p;
        }
        ll E = CRT(sumE);
        ll pe = modpow(p % M, E % (M - 1), M);
        ans = (i128)ans * pe % M;
    }
    cout << ans << "\n";
    return 0;
}
