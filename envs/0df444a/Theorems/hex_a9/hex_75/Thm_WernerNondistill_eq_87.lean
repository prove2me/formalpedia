-- Prove2me | Theorems.hex_a9.hex_75.Thm_WernerNondistill_eq_87
-- name    : WernerNondistill.eq_87
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:26.966855+00:00
-- url     : https://prove2.me/theorems/a975c2fc-5d31-5e22-9e8a-965650be3d47
-- title:
--   Eq. (87) — closed form of $p_k-r_k$; $p_k>r_k$ for $a>0$; $\gamma_k>\eta_k$
-- statement:
--   For every $k\ge2$ and every real $a$,
--   $$p_k(a)-r_k(a)=\begin{cases}2a^k,&k\text{ odd},\\2a^k+\sum_{1\le j<k/2,\ j\text{ odd}}\binom kj a^{k-j}+\mathbb 1\{k/2\text{ odd}\}\frac12\binom k{k/2}a^{k/2},&k\text{ even};\end{cases}$$
--   hence $p_k(a)>r_k(a)$ for every $a>0$, and $\gamma_k>\eta_k$.
--
--   Differences from the source:
--   - generalization: the identity (87) for a ∈ [0, 1/2], the range where (85)–(86) are introduced → the polynomial identity for every real a; reason: both sides are the same polynomial expressions; the identity on [0, 1/2] is a special case
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Eq. (87) (p_k − r_k and γ_k > η_k), p. 16

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Eq. (87), p. 16: "direct comparison with Equations (85) and (86) yields
`p_k(a) − r_k(a) = 2a^k` for `k` odd, and
`2a^k + ∑_{1≤j<k/2, j odd} C(k, j) a^{k−j} + 1{k/2 odd} ½ C(k, k/2) a^{k/2}` for `k` even (87). Hence
`p_k(a) > r_k(a)` for `a > 0`, and consequently `γ_k > η_k`."
-/

open Matrix

namespace WernerNondistill

/-- **Eq. (87).** For `k ≥ 2`: the closed form of `p_k − r_k` (as polynomials, every real `a`),
`r_k(a) < p_k(a)` for `a > 0`, and `η_k < γ_k`. -/
theorem eq_87 (k : ℕ) (hk : 2 ≤ k) :
    (∀ a : ℝ, pPoly k a - rPoly k a =
      if Odd k then 2 * a ^ k
      else 2 * a ^ k + ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j)
        + (if Odd (k / 2) then 1 / 2 * (k.choose (k / 2) : ℝ) * a ^ (k / 2) else 0)) ∧
    (∀ a : ℝ, 0 < a → rPoly k a < pPoly k a) ∧
    eta k < gamma k := by sorry

end WernerNondistill
