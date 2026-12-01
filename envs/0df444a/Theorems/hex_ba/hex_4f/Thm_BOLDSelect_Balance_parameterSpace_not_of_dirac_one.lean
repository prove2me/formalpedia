-- Prove2me | Theorems.hex_ba.hex_4f.Thm_BOLDSelect_Balance_parameterSpace_not_of_dirac_one
-- name    : BOLDSelect.Balance.parameterSpace_not_of_dirac_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:26:47.835553+00:00
-- url     : https://prove2.me/theorems/ba4fbf8c-be6a-5449-9f53-95605d78f184
-- title:
--   The parameter-space convention excludes Bernoulli families
-- statement:
--   This records a limitation of the standing parameter-space convention: it excludes Bernoulli sampling distributions.
--
--   Let $x$ be an alternative whose family member with mean parameter $1$ is the point mass $\delta_1$, and whose true sampling distribution $F_x(\mu_x)$ gives positive probability to the value $1$. Then the standing convention on the parameter spaces $\Theta$ (the `ParameterSpace` predicate of the mission's definitions) fails, whatever $\Theta$, $H_x=[a_x,b_x]$ and the other families are.
--
--   Indeed, the convention requires every sample of $x$ to lie in the open set $\Theta_x$, so $1\in\Theta_x$. It also requires the rate function $I_x(u;\theta)$ to be finite for $(u,\theta)$ near $(1,1)$. But the rate function of $\delta_1$ is
--
--   $$
--   I_x(u;1)=\sup_{\gamma}\gamma(u-1)=+\infty\qquad(u\neq1).
--   $$
--
--   In particular, for a Bernoulli family $F_x(\theta)=\mathrm{Bernoulli}(\theta)$ with $0<\mu_x<1$ the convention never holds, so the formalized Theorems 1–4 of the mission are vacuous for Bernoulli sampling. The source intends to cover this case: Step 1 of Figure 1 "is needed to accommodate discrete sampling distributions (for example, if $F_x$ is Bernoulli)" (p. 3372), and Assumption 3 "enables us to handle discrete distributions (for example, one can verify that it holds for Bernoulli distributions)" (p. 3374).
--
--   **Formalization Note** The hypotheses are `Fam x 1 = Measure.dirac 1` and `Fam x (μ x) {1} ≠ 0`; the conclusion is `¬ ParameterSpace Fam μ Θ a b`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 (Step 1 accommodates Bernoulli) and §4 p. 3374 (Assumption 3 holds for Bernoulli); the convention is the mission definition ParameterSpace (§2-§3, pp. 3369-3372).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem parameterSpace_not_of_dirac_one {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (x : Fin M)
    (h1 : Fam x 1 = Measure.dirac 1) (hmass : Fam x (μ x) {1} ≠ 0) :
    ¬ ParameterSpace Fam μ Θ a b := by sorry

end BOLDSelect.Balance
