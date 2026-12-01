-- Prove2me | Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
-- name    : BOLDSelect.Balance.rateI_self_eq_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:02:37.450872+00:00
-- url     : https://prove2.me/theorems/9f55e49d-238b-5809-8fea-f38f1b1db8b2
-- title:
--   The rate function vanishes at the mean: $I_x(\theta;\theta) = 0$
-- statement:
--   Let $F_x(\theta)$ be a probability law on $\mathbb R$ with finite mean equal to $\theta$, and let
--
--   $$I_x(u;\theta) = \sup_{\gamma \in \mathbb R} \big(\gamma u - \log \mathbb E\, e^{\gamma W}\big), \qquad W \sim F_x(\theta),$$
--
--   be its rate function (the log-moment generating function may take the value $+\infty$). Then the rate function vanishes at the mean:
--
--   $$I_x(\theta;\theta) = 0.$$
--
--   Together with nonnegativity of $I_x$, this says that $u = \theta$ is a global minimiser of $u \mapsto I_x(u;\theta)$. It is the starting point of the statement in §4 of the paper that $I_x(\cdot;\theta)$ has a unique zero at $u=\theta$, and it is used whenever a plug-in rate $I^n_x(\cdot) = I_x(\cdot;\theta^n_x)$ is evaluated at or near the current sample mean.
--
--   **Formalization Note** The mean condition is stated as integrability of the identity together with $\int t\,dF_x(\theta)(t) = \theta$, exactly as in the parameter-space convention `ParameterSpace` of the mission.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (definition of I_x(u;mu_x) as the Fenchel-Legendre transform of Psi_x) and §4 p. 3373 ("Assumptions 1-2 ... ensure that I_x(u;theta) has a unique zero at u = theta")

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory
open scoped ENNReal

namespace BOLDSelect.Balance

/-- If the law `Fam x θ` is an integrable probability measure with mean `θ`, its rate function
vanishes at `θ` (Jensen's inequality `E e^{γW} ≥ e^{γθ}`). -/
theorem rateI_self_eq_zero {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) : rateI Fam x θ θ = 0 := by sorry

end BOLDSelect.Balance
