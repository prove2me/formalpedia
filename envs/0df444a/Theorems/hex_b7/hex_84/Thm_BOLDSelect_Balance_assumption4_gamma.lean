-- Prove2me | Theorems.hex_b7.hex_84.Thm_BOLDSelect_Balance_assumption4_gamma
-- name    : BOLDSelect.Balance.assumption4_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:27:25.297384+00:00
-- url     : https://prove2.me/theorems/b784d9fd-b827-55a6-96e0-0cac733e17e1
-- title:
--   Assumption 4 for gamma distributions
-- statement:
--   Assumption 4 holds for gamma sampling distributions with known shapes.
--
--   Fix shapes $k_x>0$. For $\theta>0$ let $F_x(\theta)$ be the gamma law with shape $k_x$ and mean $\theta$ (rate $k_x/\theta$); for $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. On the effective domain $(0,\infty)^2$ the rate function is $I_x(u;\theta)=k_x\big(\frac u\theta-1-\log\frac u\theta\big)$, and $D_x(u;\theta)=k_x\big(\frac1\theta-\frac1u\big)$. Their $\theta$-derivatives are
--
--   $$
--   \frac{\partial I_x}{\partial\theta}(u;\theta)=k_x\Big(-\frac{u}{\theta^2}+\frac1\theta\Big),\qquad
--   \frac{\partial D_x}{\partial\theta}(u;\theta)=-\frac{k_x}{\theta^2},
--   $$
--
--   and both are continuously differentiable in $(u,\theta)$ on the effective domain. Hence Assumption 4 of the source holds.
--
--   Together with the companion theorem verifying the parameter-space convention and Assumptions 1–3, this shows that gamma families satisfy all four assumptions of the source. This is in line with its remark that the assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373).
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else dirac θ`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumption 4, p. 3374; 'all four can be shown to hold on a variety of useful output distributions', p. 3373.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem assumption4_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ) :
    Assumption4 Fam := by sorry

end BOLDSelect.Balance
