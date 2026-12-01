-- Prove2me | Theorems.hex_84.hex_8c.Thm_BOLDSelect_Balance_assumption2_bernoulli
-- name    : BOLDSelect.Balance.assumption2_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:10:29.940498+00:00
-- url     : https://prove2.me/theorems/848c110b-f8dc-510d-8ade-6e8a44bbf3d5
-- title:
--   Assumption 2 holds for Bernoulli distributions
-- statement:
--   Assumption 2 holds for Bernoulli sampling distributions whenever the intervals $H_x$ lie strictly inside $(0,1)$.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Let $H_x=[a_x,b_x]$ with $0<a_x$ and $b_x<1$. Then:
--
--   1. at every point $(u,\theta)$ of the effective domain with $\theta\in H_x$, the rate function $I_x$ and its derivative $D_x=\partial_uI_x$ are jointly continuous;
--   2. for every $\varepsilon>0$ there is $\delta>0$ such that
--
--   $$
--   \theta\in H_x,\ |u-\theta|<\delta\ \Longrightarrow\ I_x(u;\theta)<\varepsilon\ \text{ and }\ |D_x(u;\theta)|<\varepsilon .
--   $$
--
--   On the effective domain $(0,1)^2$ the rate is the binary relative entropy $I(u;\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ and $D(u;\theta)=\operatorname{logit}u-\operatorname{logit}\theta$. The uniform smallness in (2) rests on the bounds
--
--   $$
--   I(u;\theta)\le\frac{(u-\theta)^2}{\theta(1-\theta)},\qquad |D(u;\theta)|\le\frac{2|u-\theta|}{r}\quad(u,\theta\in[r,1-r]).
--   $$
--
--   The source states that its four assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373), and names Bernoulli distributions for Assumption 3 (p. 3374). This theorem supplies Assumption 2 for that family. The strict inclusion $H_x\subset(0,1)$ is necessary, since $D(u;\theta)$ is unbounded as $\theta\to0$ or $\theta\to1$.
--
--   **Formalization Note** The member is `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` with `c = max 0 (min 1 θ)`. Continuity of `rateI` is continuity of an `EReal`-valued function.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumption 2, p. 3373 ("all four can be shown to hold on a variety of useful output distributions"), and the Bernoulli remark before Assumption 3, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem assumption2_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (a b : Fin M → ℝ) (hab : ∀ x, 0 < a x ∧ b x < 1) :
    Assumption2 Fam a b := by sorry

end BOLDSelect.Balance
