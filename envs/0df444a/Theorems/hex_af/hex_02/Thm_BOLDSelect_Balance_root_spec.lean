-- Prove2me | Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
-- name    : BOLDSelect.Balance.root_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:34.674605+00:00
-- url     : https://prove2.me/theorems/af02bfc1-4083-5937-bc89-201dfb489149
-- title:
--   Equation (10) has a solution between the sample means, and $u^n_{x,y}$ solves it
-- statement:
--   Let $x\ne y$ be two alternatives with sample sizes $N_x,N_y\ge0$ and parameters (sample means) $\theta_x,\theta_y$. Assume:
--
--   1. $F_x(\theta_x)$ and $F_y(\theta_y)$ are probability laws with finite means $\theta_x$ and $\theta_y$;
--   2. for every $u$ between $\theta_x$ and $\theta_y$, the pairs $(u,\theta_x)$ and $(u,\theta_y)$ lie in the effective domains $\mathcal D_x$, $\mathcal D_y$ (where the rate functions are finite nearby).
--
--   Then equation (10) of the paper,
--
--   $$N_x\,D_x(u;\theta_x)+N_y\,D_y(u;\theta_y)=0,$$
--
--   has a solution $u$ between $\theta_x$ and $\theta_y$. In particular, the point $u_{x,y}$ used by BOLD in (11)–(13) is such a solution and lies between the two sample means.
--
--   The paper introduces $u^n_{x,y}$ as "the solution to (10)" (p. 3372) without discussing existence. Under the parameter-space convention, hypothesis 2 holds for all plug-in sample means. So the lemma shows that BOLD's quantities $\Gamma^n_{x,y}$ and the ratios in (12) are always evaluated at a genuine solution of (10), never at the fallback value used in the formal definition.
--
--   **Formalization Note** `root` is defined as a chosen solution in the segment `uIcc (θ x) (θ y)` when one exists, and as `θ x` otherwise. This lemma shows that the first case always applies under the stated hypotheses. Uniqueness of the solution is not claimed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 pp. 3371-3372, equation (10) and the definition of u^n_{x,y}, (11)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Equation (10) `N_x D_x(u;θ_x) + N_y D_y(u;θ_y) = 0` has a solution between `θ_x` and `θ_y`
whenever both laws have their parameters as means and the segment between the parameters lies in
both effective domains; consequently `u_{x,y} = root Fam N θ x y` is such a solution. -/
theorem root_spec {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ uIcc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ uIcc (θ x) (θ y), (u, θ y) ∈ effDom Fam y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) ∧
      (N x : ℝ) * rateD Fam x (root Fam N θ x y) (θ x) +
        (N y : ℝ) * rateD Fam y (root Fam N θ x y) (θ y) = 0 := by sorry

end BOLDSelect.Balance
