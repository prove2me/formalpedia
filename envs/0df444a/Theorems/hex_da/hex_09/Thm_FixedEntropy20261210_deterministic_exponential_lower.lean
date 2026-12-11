-- Prove2me | Theorems.hex_da.hex_09.Thm_FixedEntropy20261210_deterministic_exponential_lower
-- name    : FixedEntropy20261210.deterministic_exponential_lower
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T20:42:54.465771+00:00
-- url     : https://prove2.me/theorems/da09223a-8ef3-5c14-bc6d-8ca59b0ea55d
-- title:
--   Fixed-negative-entropy lower bound in deterministic exponential dimension
-- statement:
--   Let $T\ge1$, $L>0$ and $d\ge2^{T+1}$. Every deterministic algorithm with at most $T$ exact interior function-value and tangent-gradient queries has a valid fixed-negative-entropy relatively smooth objective for which its closed-simplex output has error at least $L\log d/[128(T+1)]$. Combined with the upper bound $L\log d/T$, this gives order $L\log d/T$ in this dimension range.
--
--   ## Proof via nested coordinate sets
--
--   For a compact convex set $W\subset[1,B]^m$, set $F_W(x)=L\max_{w\in W}\langle x,\log w\rangle$. Convexity follows from the maximum of affine functions. Relative smoothness follows because $h-F_W/L$ is the partial minimum over $W$ of the jointly convex sum $\sum_j x_j\log(x_j/w_j)$. The maximizer $\omega$ is unique at an interior query. Its logarithm gives the gradient after tangent projection. Adding a vector $w$ preserves both the value and gradient whenever $\langle x,(w-\omega)/\omega\rangle\le0$, by concavity of the log objective. These are the log-interpolation facts used in Aguirre and Ostrovskii, Proposition 13.
--
--   Let $n=T+1$ and $R=\lfloor d^{1/n}\rfloor\ge2$. Start with $m=R^n$ coordinates. Choose nested sets $A_0\supset\cdots\supset A_n$ with $|A_i|=R^{n-i}$ and shells $S_i=A_{i-1}\setminus A_i$. The $i$-th vector $w_i$ equals $c$ outside $A_{i-1}$, $B$ on $S_i$, and $1$ on $A_i$, where $1<c<B$. Use the prefix hull of $w_1,\ldots,w_i$ at the $i$-th query. Select $S_i$ from the largest masses of $x_i$ in $A_{i-1}$. Every later shell then satisfies $x_i(S_k)\le R^{i-k}x_i(S_i)$, and $x_i(A_i)\le x_i(S_i)/(R-1)$.
--
--   For the maximizer $\omega$ in the prefix hull, $\omega_j=1$ on $A_i$ and $\omega_j\le B$ everywhere. Hence for $k>i$,
--
--   $$
--    \left\langle x_i,\frac{w_k-w_i}{\omega}\right\rangle
--    \le -\frac{B-c}{B}x_i(S_i)+(c-1)x_i(A_i\setminus A_k)+(B-c)x_i(S_k).
--   $$
--
--   The two mass bounds make this nonpositive if $(B-c)(1/B-1/R)\ge(c-1)/(R-1)$. This holds with $B=3/2$, $c=17/16$ for $R=2,3$, and with $B=R^{1/2}$, $c=R^{1/4}$ for $R\ge4$. Since $w_i$ is in the prefix hull, the log-interpolation condition holds for every later vector. The full hull therefore realizes the complete adaptive value-and-gradient transcript.
--
--   After the last query, choose $A_n$ to leave a coordinate of smallest mass in the algorithm's output within $A_{n-1}$. Then $\widehat x(A_n)\le1/R$. The full objective has minimum zero, attained on $A_n$, and its last vector implies $F(\widehat x)\ge L\log c\,(1-\widehat x(A_n))$. Use $\log c\ge(\log R)/32$ and $\log R\ge(\log d)/(2n)$. To pass from $m$ to arbitrary $d\ge m$, partition the $d$ coordinates into $m$ nonempty groups and compose with group summation. The KL log-sum inequality preserves relative smoothness and tangent gradients are obtained by lifting and projecting the group gradient. The logarithmic upper bound is the standard entropy mirror-descent bound recorded separately.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026). Introduction, exponential-dimension regime. Author proof note on entropy relative smoothness dated 8 December 2026, Theorem 1 and Sections 2–3. Logarithmic interpolation follows Aguirre–Ostrovskii, Proposition 13, https://arxiv.org/html/2607.27476v1#S2.

import Definitions.hex_31.hex_d0.Def_FixedEntropy20261210_Oracle

open FixedEntropy20261210

theorem FixedEntropy20261210.deterministic_exponential_lower
    (d T : ℕ) (L : ℝ) (hT : 1 ≤ T) (hL : 0 < L) (hd : 2^(T+1) ≤ d) :
    Unavoidable d T L (L * Real.log (d : ℝ) / (128*((T : ℝ)+1))) := by sorry
