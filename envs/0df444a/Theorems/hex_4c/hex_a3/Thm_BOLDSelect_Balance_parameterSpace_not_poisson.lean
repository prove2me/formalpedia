-- Prove2me | Theorems.hex_4c.hex_a3.Thm_BOLDSelect_Balance_parameterSpace_not_poisson
-- name    : BOLDSelect.Balance.parameterSpace_not_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:30:00.684167+00:00
-- url     : https://prove2.me/theorems/4ca31623-83d4-576c-9f75-42d4c0870dd2
-- title:
--   The parameter-space convention excludes Poisson sampling distributions
-- statement:
--   This records a limitation of the standing parameter-space convention: it excludes Poisson sampling distributions.
--
--   Let every alternative have a Poisson family: for $\theta>0$, $F_x(\theta)$ is the Poisson distribution with mean $\theta$ on $\{0,1,2,\dots\}\subset\mathbb R$, and for $\theta\le0$ it is the point mass $\delta_\theta$. Then for any means $\mu$, any sets $\Theta_x$ and any intervals $H_x=[a_x,b_x]$, the standing convention on the parameter spaces (the `ParameterSpace` predicate of the mission's definitions) fails.
--
--   The reason is the atom at $0$. The convention requires every sample of $x$ to lie in the open set $\Theta_x$. A Poisson sample equals $0$ with probability $e^{-\mu_x}>0$, so $0\in\Theta_x$. The convention also requires the rate function $I_x(u;\theta)$ to be finite for $(u,\theta)$ in a neighbourhood of $(0,0)$. But $F_x(0)=\delta_0$, whose rate function is
--
--   $$
--   I_x(u;0)=\sup_{\gamma}\gamma u=+\infty\qquad(u\neq0).
--   $$
--
--   Hence the formalized Theorems 1–4 of the mission are vacuous for Poisson sampling, as `parameterSpace_not_of_dirac_one` shows for Bernoulli sampling. The source intends to cover discrete distributions: Step 1 of Figure 1 "is needed to accommodate discrete sampling distributions" (p. 3372). The explicit closed forms of (12)–(13) and the optimality theory (5)–(6) for Poisson families are unaffected, since they do not use the convention.
--
--   **Formalization Note** The family is `(poissonMeasure θ.toNNReal).map Nat.cast` for $\theta>0$ and `Measure.dirac θ` otherwise. If $\mu_x\le0$ the true law is itself a point mass and the same argument applies at $\mu_x$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Figure 1 Step 1 and the discussion of discrete distributions, p. 3372; Assumption 3 discussion, p. 3374; parameter-space convention of the mission definitions.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem parameterSpace_not_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (x : Fin M) :
    ¬ ParameterSpace Fam μ Θ a b := by sorry

end BOLDSelect.Balance
