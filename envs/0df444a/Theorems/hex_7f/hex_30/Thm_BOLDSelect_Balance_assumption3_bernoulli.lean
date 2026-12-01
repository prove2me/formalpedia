-- Prove2me | Theorems.hex_7f.hex_30.Thm_BOLDSelect_Balance_assumption3_bernoulli
-- name    : BOLDSelect.Balance.assumption3_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:58:03.893893+00:00
-- url     : https://prove2.me/theorems/7f3085e4-095d-5b27-af37-25abf9915062
-- title:
--   Assumption 3 holds for Bernoulli distributions
-- statement:
--   Assumption 3 holds for Bernoulli sampling distributions, as asserted in the source.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$. For $\theta\notin[0,1]$ the parameter is clamped to $[0,1]$, so the member is $\delta_0$ for $\theta<0$ and $\delta_1$ for $\theta>1$. Then Assumption 3 holds with constant $C=1$:
--
--   $$
--   |D_x(u;\theta)|\le|D_y(\theta;u)|\qquad\text{for all }u\neq\theta\text{ with }(u,\theta),(\theta,u)\text{ in the effective domains.}
--   $$
--
--   In fact the effective domain is contained in $(0,1)\times(0,1)$. There the rate function is the binary relative entropy
--
--   $$
--   I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta},
--   $$
--
--   so $D(u;\theta)=\operatorname{logit}u-\operatorname{logit}\theta$ with $\operatorname{logit}p=\log\frac{p}{1-p}$. Hence $D_x(u;\theta)=-D_y(\theta;u)$.
--
--   The source introduces Assumption 3 to handle discrete distributions, for which a sample mean of one alternative can coincide with the true mean of another. It states that "one can verify that it holds for Bernoulli distributions" (p. 3374).
--
--   **Formalization Note** The member is the measure `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` on `ℝ` with `c = max 0 (min 1 θ)`; the rate function is computed from the definition of `rateI` (Legendre transform of the log-moment generating function).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion before Assumption 3, p. 3374 ("one can verify that it holds for Bernoulli distributions").

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem assumption3_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)) :
    Assumption3 Fam := by sorry

end BOLDSelect.Balance
