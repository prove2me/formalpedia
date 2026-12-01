-- Prove2me | Theorems.hex_76.hex_b5.Thm_BOLDSelect_Balance_rateD_nonneg_of_ge
-- name    : BOLDSelect.Balance.rateD_nonneg_of_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:22.23608+00:00
-- url     : https://prove2.me/theorems/76b54e8b-1d20-5b12-8268-6c5e5409b34d
-- title:
--   $D_x(u;\theta)\ge0$ for $u\ge\theta$
-- statement:
--   Let $F_x(\theta)$ be a probability law with finite mean $\theta$, with rate function $I_x(\cdot;\theta)$ and derivative $D_x(u;\theta)=\partial I_x(u;\theta)/\partial u$. Let $u\ge\theta$, and suppose that every pair $(v,\theta)$ with $v\in[\theta,u]$ lies in the effective domain $\mathcal D_x$. Then
--
--   $$D_x(u;\theta)\ge0.$$
--
--   This is the mirror image of the statement $D_x(u;\theta)\le 0$ for $u\le\theta$. The rate function is convex with minimum $0$ at the mean, hence nondecreasing to the right of the mean. It gives the sign structure of equation (10) used to locate its solution $u^n_{x,y}$ between the sample means.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3371 (D_x = dI_x/du, equations (9)-(10)) and §4 p. 3373

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Right of the mean the derivative of the rate function is nonnegative: if `θ ≤ u` and
`[θ, u] × {θ}` lies in the effective domain, then `0 ≤ D_x(u;θ)`. -/
theorem rateD_nonneg_of_ge {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) (u : ℝ) (hu : θ ≤ u)
    (hdom : ∀ v ∈ Icc θ u, (v, θ) ∈ effDom Fam x) : 0 ≤ rateD Fam x u θ := by sorry

end BOLDSelect.Balance
