-- Prove2me | Theorems.hex_a0.hex_27.Thm_BOLDSelect_Balance_assumption4_bernoulli
-- name    : BOLDSelect.Balance.assumption4_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:12:43.257303+00:00
-- url     : https://prove2.me/theorems/a027d54d-d7de-57a3-ab29-c9e4e0fb9e09
-- title:
--   Assumption 4 holds for Bernoulli distributions
-- statement:
--   Assumption 4 holds for Bernoulli sampling distributions.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Then for every alternative $x$ the partial derivatives
--
--   $$
--   \frac{\partial I_x}{\partial\theta}(u;\theta)=-\frac u\theta+\frac{1-u}{1-\theta},\qquad
--   \frac{\partial D_x}{\partial\theta}(u;\theta)=-\frac1\theta-\frac1{1-\theta}
--   $$
--
--   exist on the effective domain $\mathcal D_x\subseteq(0,1)^2$. As functions of $(u,\theta)$ they are continuously differentiable on $\mathcal D_x$. Here $I_x(u;\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ is the binary relative entropy and $D_x=\partial_uI_x$.
--
--   The source states that its four assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373), and names Bernoulli distributions for Assumption 3 (p. 3374). Together with the platform's companion theorems for Assumptions 1–3, this shows that the Bernoulli family meets all four assumptions of the source, with $H_x\subset(0,1)$ for Assumptions 1–2.
--
--   **Formalization Note** The member is `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` with `c = max 0 (min 1 θ)`. The θ-derivatives are Lean `deriv`s of the real-valued `toReal` of `rateI` and of `rateD`, and the conclusion is `Assumption4 Fam`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumption 4, p. 3374 ("all four can be shown to hold on a variety of useful output distributions", p. 3373), and the Bernoulli remark before Assumption 3, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem assumption4_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)) :
    Assumption4 Fam := by sorry

end BOLDSelect.Balance
