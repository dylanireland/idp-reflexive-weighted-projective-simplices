/* search.c: IDP reflexive simplices with given multiplicities x_1, ..., x_d, sorted by divisibility poset.
 *
 * Notation of the paper: r_1 < ... < r_d are the distinct entries of q, N = 1 + sum x_i r_i, S_i = N / r_i, and
 *     w(b) = b - sum x_i floor(b / S_i)          (the height of the lattice point u(b), 0 <= b < N),
 *     c is below b   if   c <= b and c mod S_i <= b mod S_i for all i.
 * The simplex is IDP if and only if every b with w(b) >= 2 has a c with w(c) = 1 below it (Lemma 2.1).
 *
 * The program lists all solutions of  sum x_i / S_i + 1/N = 1,  S_1 > ... > S_d,  S_i | N,  that satisfy the necessary
 * condition w(S_j) = 1 for all j. The condition for S_j contains only S_j, ..., S_d, so it is used as soon as S_j is chosen.
 * Then every solution is tested.
 *  - short search: b = a S_i + t with (a + 1)(t + 1) <= K. Everything below b has the form l S_i + s with l <= a and s <= t,
 *    so such a b is decided at once, however large N is. If nothing of height 1 is below b, the simplex is not IDP.
 *  - full test, if N <= LIMIT: all multiples b of S_1, ..., S_d. (For all other b the number 1 is below b.)
 * What is left is counted as "open". So a poset with "idp + open" at most 1 has at most one IDP reflexive simplex.
 *
 * usage: search K LIMIT x_1 ... x_d              all posets, d at most 5
 *        search -m P K LIMIT x_1 ... x_d         only the poset P. The binary digits of P, the lowest one first, stand for
 *                                                1<2, 1<3, ..., 1<d, 2<3, ..., (d-1)<d. In the paper A is 86 and B is 58.
 * compile: cc -O2 -o search search.c
 * output:  one line for x, then one line for every poset that does not have exactly one IDP simplex and nothing open, with
 *          up to four vectors r that are IDP and up to four open ones, marked with "?".
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long ll;
typedef __int128 big;

static int d, at[8][8], only = -1;
static ll x[8], X[8], S[8], N, K, LIMIT;
static int idp[1 << 15], left[1 << 15];
static ll example[1 << 15][4][8], big_one[1 << 15][4][8];
static ll solutions, yes, no, open_;

static ll height(ll b)
{
    ll h = b;
    for (int i = 0; i < d; i++) h -= x[i] * (b / S[i]);
    return h;
}

static int below(ll c, ll b)
{
    if (c > b) return 0;
    for (int i = 0; i < d; i++) if (c % S[i] > b % S[i]) return 0;
    return 1;
}

static int multiple(ll b)
{
    for (int i = 0; i < d; i++) if (b % S[i] == 0) return 1;
    return 0;
}

static ll short_search(void)
{
    for (int i = 0; i < d; i++)
        for (ll a = 0; a < K && a * S[i] < N; a++)
            for (ll t = 0; (a + 1) * (t + 1) <= K && t < S[i] && a * S[i] + t < N; t++) {
                ll b = a * S[i] + t;
                int found = 0;
                if (b == 0 || !multiple(b) || height(b) < 2) continue;
                for (ll l = 0; l <= a && !found; l++)
                    for (ll s = 0; s <= t && !found; s++) {
                        ll c = l * S[i] + s;
                        if (c > 0 && below(c, b) && height(c) == 1) found = 1;
                    }
                if (!found) return b;
            }
    return 0;
}

#define FAV 24
static ll full_test(void)
{
    static ll *one, room;
    for (int j = 0; j < d; j++) {                     /* the multiples b of S_j, and only multiples of S_j can be below them */
        ll n = 0, step[8], res[8], h = 0, fav[FAV][8], dh = height(S[j]);
        int nf = 0;
        for (int i = 0; i < d; i++) { step[i] = S[j] % S[i]; res[i] = 0; }
        for (ll b = S[j]; b < N; b += S[j]) {
            h += dh;                                  /* h = w(b) and res[i] = b mod S_i */
            for (int i = 0; i < d; i++) {
                res[i] += step[i];
                if (res[i] >= S[i]) { res[i] -= S[i]; h -= x[i]; }
            }
            if (h == 1) {
                if (n == room) { room = room ? 2 * room : 4096; one = realloc(one, room * sizeof(ll)); if (!one) exit(3); }
                one[n++] = b;
                if (nf < 4) { memcpy(fav[nf], res, sizeof res); nf++; }
                continue;
            }
            int found = 0;
            for (int f = 0; f < nf && !found; f++) {
                found = 1;
                for (int i = 0; i < d; i++) if (fav[f][i] > res[i]) { found = 0; break; }
            }
            for (ll k = 0; k < n && !found; k++) {
                ll r[8] = {0};
                found = 1;
                for (int i = 0; i < d; i++) { r[i] = one[k] % S[i]; if (r[i] > res[i]) { found = 0; break; } }
                if (found) memcpy(fav[nf < FAV ? nf++ : 4 + (int)(k % (FAV - 4))], r, sizeof r);   /* try it first next time */
            }
            if (!found) return b;
        }
    }
    return 0;
}

static void leaf(void)
{
    int m = 0;
    for (int i = 0; i < d; i++) for (int j = i + 1; j < d; j++) if (S[i] % S[j] == 0) m |= 1 << at[i][j];
    solutions++;
    if (short_search()) { no++; return; }
    if (N > LIMIT) {
        open_++;
        if (left[m] < 4) for (int i = 0; i < d; i++) big_one[m][left[m]][i] = N / S[i];
        left[m]++;
        return;
    }
    if (full_test()) { no++; return; }
    yes++;
    if (idp[m] < 4) for (int i = 0; i < d; i++) example[m][idp[m]][i] = N / S[i];
    idp[m]++;
}

static int fits(int i)                                /* the relations of S_i with S_(i+1), ..., S_d */
{
    if (only >= 0) for (int j = i + 1; j < d; j++) if ((S[i] % S[j] == 0) != (only >> at[i][j] & 1)) return 0;
    return 1;
}

static big gcd(big a, big b) { while (b) { big t = a % b; a = b; b = t; } return a; }

/* what is left of the sum is P/Q. For i = 0 put g = P S_1 - x_1 Q. Then N = Q S_1 / g, and S_1 | N means g | Q. */
static void choose(int i, big P, big Q)
{
    if (i == 0) {
        for (big a = 1; a * a <= Q; a++) {
            if (Q % a) continue;
            for (int half = 0; half < 2; half++) {
                big g = half ? Q / a : a;
                if (half && g == a) break;
                if ((x[0] * Q + g) % P) continue;
                big s = (x[0] * Q + g) / P, n = Q / g * s;
                if (d > 1 && s <= S[1]) continue;
                S[0] = (ll)s;
                if (!fits(0)) continue;
                if (n > (big)4000000000000000000LL) { printf("N too large\n"); exit(2); }
                N = (ll)n;
                int good = height(S[0]) == 1;
                for (int k = 0; k < d; k++) if (N % S[k]) good = 0;
                if (good) leaf();
            }
        }
        return;
    }
    big lo = x[i] * Q / P + 1, hi = (X[i] + 1) * Q / P;   /* x_i/S_i < P/Q <= (x_1 + ... + x_i + 1)/S_i */
    if (i < d - 1 && lo <= S[i + 1]) lo = S[i + 1] + 1;
    for (big s = lo; s <= hi; s++) {
        ll h = (ll)s - x[i];
        for (int k = i + 1; k < d; k++) h -= x[k] * ((ll)s / S[k]);
        if (h != 1) continue;
        S[i] = (ll)s;
        if (!fits(i)) continue;
        big p = P * s - x[i] * Q, q = Q * s, g = gcd(p, q);
        choose(i - 1, p / g, q / g);
    }
}

int main(int argc, char **argv)
{
    if (argc > 2 && !strcmp(argv[1], "-m")) { only = atoi(argv[2]); argv += 2; argc -= 2; }
    d = argc - 3;
    if (d < 1 || d > 5) { printf("usage: search [-m P] K LIMIT x_1 ... x_d, d at most 5\n"); return 1; }
    K = atoll(argv[1]); LIMIT = atoll(argv[2]);
    int bits = 0, posets = 0, none = 0, one = 0, several = 0, maybe = 0, atmost = 0;
    for (int i = 0; i < d; i++) for (int j = i + 1; j < d; j++) at[i][j] = bits++;
    for (int i = 0; i < d; i++) { x[i] = atoll(argv[3 + i]); X[i] = x[i] + (i ? X[i - 1] : 0); }
    for (int i = 0; i < 8; i++) S[i] = 1LL << 62;         /* values that are not chosen yet count nothing in height() */
    choose(d - 1, 1, 1);
    static char text[1 << 20];
    char *o = text;
    for (int m = 0; m < 1 << bits; m++) {
        int transitive = only < 0 || m == only;
        for (int a = 0; a < d; a++) for (int b = a + 1; b < d; b++) for (int c = b + 1; c < d; c++)
            if (m >> at[a][b] & 1 && m >> at[b][c] & 1 && !(m >> at[a][c] & 1)) transitive = 0;
        if (!transitive) continue;
        posets++;
        if (idp[m] >= 2) several++;
        else if (idp[m] == 1 && !left[m]) one++;
        else if (idp[m] == 0 && !left[m]) none++;
        else maybe++;
        if (idp[m] + left[m] <= 1) atmost++;
        if (idp[m] == 1 && !left[m]) continue;
        o += sprintf(o, "  {");
        for (int i = 0; i < d; i++) for (int j = i + 1; j < d; j++) if (m >> at[i][j] & 1) o += sprintf(o, " %d<%d", i + 1, j + 1);
        o += sprintf(o, " } idp %d open %d:", idp[m], left[m]);
        for (int e = 0; e < 8; e++) {
            if (e < 4 ? e >= idp[m] : e - 4 >= left[m]) continue;
            ll *r = e < 4 ? example[m][e] : big_one[m][e - 4];
            o += sprintf(o, e < 4 ? " (" : " ?(");
            for (int i = 0; i < d; i++) o += sprintf(o, i ? ",%lld" : "%lld", r[i]);
            o += sprintf(o, ")");
        }
        o += sprintf(o, "\n");
    }
    printf("x");
    for (int i = 0; i < d; i++) printf(" %lld", x[i]);
    printf(" solutions %lld idp %lld not %lld open %lld", solutions, yes, no, open_);
    printf(" | posets %d: none %d one %d several %d undecided %d | at most one %d\n%s", posets, none, one, several, maybe, atmost, text);
    return 0;
}
