-- Prove2me | Theorems.hex_c3.hex_a3.Thm_ShortPathDequant_proposition_3_1
-- name    : ShortPathDequant.proposition_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:47.171539+00:00
-- url     : https://prove2.me/theorems/c3a31f7a-5ef1-56e6-8467-ee430734faa7
-- title:
--   Correlated-pair contraction $\mathbb E[H(X)]=\rho^kH_{\min}$
-- statement:
--   Let $H(x)=\sum_{S\in\mathcal F}c_S\prod_{i\in S}x_i$ be a homogeneous degree-$k$ objective on $\{-1,1\}^n$, with $k\ge1$ and $H\not\equiv0$, and let $x^*$ be an optimum. Let $t\in\{-1,1\}^n$ have independent coordinates with $\Pr[t_i=-1]=q$ ($0\le q\le1$), and put $\rho=1-2q$ and $X=x^*\odot t$. Then every coordinate satisfies
--   $$\Pr[X_i=x^*_i]=1-q,\qquad\Pr[X_i=-x^*_i]=q,$$
--   and
--   $$\mathbb E[H(X)]=\rho^kH_{\min}.$$
--
--   Noise of rate $q$ around an optimum contracts the objective by exactly $\rho^k$. This is the input to the lower-tail bound of Proposition 3.2.
--
--   Differences from the source:
--   - encoding: probability and expectation under the product distribution with Pr[t_i = −1] = q → finite sums weighted by flipWeight q t = q^{wt t}(1−q)^{n−wt t}; reason: the point masses of that distribution on the finite cube; same values
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Proposition 3.1, p. 13 (PDF 15)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Proposition 3.1** (Correlated-pair contraction), arXiv:2604.12131v1, p. 13 (PDF 15).

`H` is a homogeneous degree-`k` objective (`k ≥ 1`, `H ≢ 0`, the standing assumptions of
Section 3.1) with optimum `x*`. Let `t` have independent coordinates with `Pr[t_i = −1] = q`
(`flipWeight q`), `ρ = 1 − 2q`, and `X = x* ⊙ t`. Then every coordinate satisfies
`Pr[X_i = x*_i] = 1 − q` and `Pr[X_i = −x*_i] = q`, and `E[H(X)] = ρ^k H_min`. -/
theorem proposition_3_1 {n k : ℕ} (hk : 1 ≤ k) (P : HomogPoly n k) (hP : ∃ x, P.eval x ≠ 0)
    (xstar : Cube n) (hxstar : P.eval xstar = Hmin P.eval) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (∀ i : Fin n,
      flipProb q (univ.filter fun t => odot xstar t i = xstar i) = 1 - q ∧
      flipProb q (univ.filter fun t => odot xstar t i ≠ xstar i) = q) ∧
    ∑ t : Cube n, flipWeight q t * P.eval (odot xstar t) = (1 - 2 * q) ^ k * Hmin P.eval := by sorry

end ShortPathDequant
