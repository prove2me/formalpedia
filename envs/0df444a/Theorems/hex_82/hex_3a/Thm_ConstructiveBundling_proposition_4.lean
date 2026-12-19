-- Prove2me | Theorems.hex_82.hex_3a.Thm_ConstructiveBundling_proposition_4
-- name    : ConstructiveBundling.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:58.734577+00:00
-- url     : https://prove2.me/theorems/823a6b7e-2e17-55e6-9cc3-152d7c66b827
-- title:
--   Proposition 4 — quality-index values: monotone virtual taste implies Assumption 3
-- statement:
--   Suppose $v$ satisfies the quality-index form $v(b,t) = g_1(b) x(t) + g_2(b) + y(t)$ and $g_1, g_2$ satisfy the expected utility property. If $\hat x(t) := x(t) - \frac{1-F(t)}{f(t)} x'(t)$ is monotonic in $t$, then Assumption 3 holds. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: g_i : ∆(B) → ℝ evaluated at deterministic bundles b → g_i (pointMass b); reason: a deterministic bundle is its point mass
--   - encoding: x′(t) → derivWithin x T t, with x differentiable on T; reason: x′ appears in the statement, so x is differentiable; the same derivative inside T
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 4, p. 14, PDF p. 16

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications

namespace ConstructiveBundling

/-- **Proposition 4** (arXiv:2502.07863v4, Proposition 4, p. 14). Suppose `v` satisfies (quality-index),
`v(b, t) = g₁(b)x(t) + g₂(b) + y(t)`. If for any `i ∈ {1, 2}`, `gᵢ` satisfies the expected utility
property, then `x̂(t) := x(t) − (1 − F(t))/f(t) · x′(t)` monotonic in `t` implies Assumption 3.
The standing assumptions of Section 2 are in force; `x` is differentiable on `T` (its derivative
`x′` is taken within `T`). -/
theorem proposition_4 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (g1 g2 : (Bundle n → ℝ) → ℝ) (x y : ℝ → ℝ) (hq : IsQualityIndex tlo thi v g1 g2 x y)
    (hg1 : HasExpectedUtilityProperty g1) (hg2 : HasExpectedUtilityProperty g2)
    (hxd : DifferentiableOn ℝ x (typeSpace tlo thi))
    (hx : MonotonicOn
      (fun t => x t - (1 - cdf tlo f t) / f t * derivWithin x (typeSpace tlo thi) t) (typeSpace tlo thi)) :
    Assumption3 tlo thi f v := by sorry

end ConstructiveBundling
