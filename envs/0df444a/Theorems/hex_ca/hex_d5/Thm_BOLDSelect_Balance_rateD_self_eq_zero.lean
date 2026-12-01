-- Prove2me | Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
-- name    : BOLDSelect.Balance.rateD_self_eq_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:06:41.108546+00:00
-- url     : https://prove2.me/theorems/cad560ae-c606-5dda-bd49-6d9224b73154
-- title:
--   The derivative of the rate function vanishes at the mean: $D_x(\theta;\theta)=0$
-- statement:
--   Let $F_x(\theta)$ be a probability law on $\mathbb R$ with finite mean $\theta$, let $I_x(u;\theta)=\sup_\gamma(\gamma u-\log\mathbb E\,e^{\gamma W})$, $W\sim F_x(\theta)$, be its rate function, and let
--
--   $$D_x(u;\theta)=\frac{\partial}{\partial u}I_x(u;\theta)$$
--
--   be its derivative in $u$. Then
--
--   $$D_x(\theta;\theta)=0.$$
--
--   The point $u=\theta$ is a global minimiser of $u\mapsto I_x(u;\theta)$ (the rate function is nonnegative and vanishes at the mean), so the derivative is zero there. This identifies the endpoints of the interval on which equation (10) is solved: at $u=\theta^n_x$ the term $N^n_x D^n_x(u)$ vanishes, which is what makes the solution $u^n_{x,y}$ of (10) lie between the two sample means.
--
--   **Formalization Note** $D_x$ is `rateD`, the derivative (Mathlib's `deriv`) of the real part of `rateI` in $u$; the statement holds whether or not $I_x(\cdot;\theta)$ is differentiable at $\theta$, with Mathlib's convention that `deriv` is $0$ at points of non-differentiability.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (I_x as the Fenchel-Legendre transform of Psi_x), §3 p. 3371 (D_x = dI_x/du, equations (9)-(10)) and §4 p. 3373 (I_x(u;theta) has its zero at u = theta)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory
open scoped ENNReal

namespace BOLDSelect.Balance

/-- If `Fam x θ` is an integrable probability law with mean `θ`, then `D_x(θ;θ) = 0`:
`u = θ` is a global minimum of `u ↦ I_x(u;θ)`. -/
theorem rateD_self_eq_zero {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) : rateD Fam x θ θ = 0 := by sorry

end BOLDSelect.Balance
