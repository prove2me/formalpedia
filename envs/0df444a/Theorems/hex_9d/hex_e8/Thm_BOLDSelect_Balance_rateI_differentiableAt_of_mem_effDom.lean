-- Prove2me | Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
-- name    : BOLDSelect.Balance.rateI_differentiableAt_of_mem_effDom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:30:14.198172+00:00
-- url     : https://prove2.me/theorems/9de8748a-8212-5012-b6f2-2e39aa417514
-- title:
--   $I_x(\cdot;\theta)$ is differentiable at every point of the effective domain
-- statement:
--   Let $F_x(\theta)$ be a probability law with rate function $I_x(u;\theta)=\sup_\gamma(\gamma u-\log\mathbb E\,e^{\gamma W})$, $W\sim F_x(\theta)$, and let $\mathcal D_x$ be the effective domain of the family: the set of pairs $(u,\theta)$ near which $(u',\theta')\mapsto I_x(u';\theta')$ is finite. If $(u,\theta)\in\mathcal D_x$, then $v\mapsto I_x(v;\theta)$ is differentiable at $v=u$, so that
--
--   $$D_x(u;\theta)=\frac{\partial I_x}{\partial u}(u;\theta)$$
--
--   is a genuine derivative.
--
--   Under the parameter-space convention of the mission, every pair $(u,\theta)$ with $\theta\in\Theta_x$ and $u$ between $\theta$ and a parameter of another alternative lies in $\mathcal D_x$. So all derivatives entering equation (10) at plug-in sample means are true derivatives, for parameters both inside and outside the intervals $H_x$ of Assumptions 1–2.
--
--   **Formalization Note** $\mathcal D_x$ is `effDom Fam x`, the interior in $\mathbb R^2$ of the set where `rateI` is finite.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3371 (D_x(u;mu) = d/du I_x(u;mu), equations (9)-(10)); standard convex-duality fact, cf. Dembo and Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Lemma 2.2.5 and Exercise 2.2.24

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- On the effective domain `effDom Fam x` (where `I_x` is finite near `(u, θ)`), the rate function
`u ↦ I_x(u;θ)` is differentiable at `u`, so `D_x(u;θ)` is a genuine derivative. -/
theorem rateI_differentiableAt_of_mem_effDom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M)
    (u θ : ℝ) (hP : IsProbabilityMeasure (Fam x θ)) (h : (u, θ) ∈ effDom Fam x) :
    DifferentiableAt ℝ (fun v => (rateI Fam x v θ).toReal) u := by sorry

end BOLDSelect.Balance
