-- Prove2me | Theorems.hex_4a.hex_f8.Thm_BOLDSelect_Balance_gammaRate_eq_of_solution
-- name    : BOLDSelect.Balance.gammaRate_eq_of_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:53:17.313041+00:00
-- url     : https://prove2.me/theorems/4af875ba-3720-56d9-88f0-329c62470c33
-- title:
--   $\Gamma_{x,y}$ is the same for every solution of (10)
-- statement:
--   This shows that the rescaled rate $\Gamma^n_{x,y}$ of (11) does not depend on which solution of equation (10) is used.
--
--   Assume the standing parameter-space convention, and let $x,y$ be alternatives with plug-in means $\theta_x\in\Theta_x$, $\theta_y\in\Theta_y$ and sample sizes $N_x,N_y$. Let $u$ be any point between $\theta_x$ and $\theta_y$ that solves (10):
--
--   $$
--   N_xD_x(u;\theta_x)+N_yD_y(u;\theta_y)=0 .
--   $$
--
--   Then
--
--   $$
--   \Gamma_{x,y}=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y)=N_xI_x(u;\theta_x)+N_yI_y(u;\theta_y),
--   $$
--
--   where $u_{x,y}$ is the solution used in the definition (11). Every solution of (10) is a minimizer of the convex function $v\mapsto N_xI_x(v;\theta_x)+N_yI_y(v;\theta_y)$ on the segment, and $\Gamma_{x,y}$ is its minimum value.
--
--   The source asserts that (10) has a unique solution (p. 3371). This can fail when a rate function is affine on an interval. The theorem shows that $\Gamma$, and with it the sampling rule (13) and the individual balance quantity of Theorem 4, is well defined without uniqueness. The terms $I_{x^*}(u)/I_x(u)$ of the total balance test (12) do depend on the chosen solution.
--
--   **Formalization Note** $u_{x,y}$ is `root Fam N θ x y`; rates are taken in $[0,\infty]$ as in `gammaRate`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10)-(11) and the uniqueness assertion, p. 3371.

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_eq_of_solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) (u : ℝ) (hu : u ∈ uIcc (θ x) (θ y))
    (heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0) :
    gammaRate Fam N θ x y =
      (N x : ℝ≥0∞) * rateE Fam x u (θ x) + (N y : ℝ≥0∞) * rateE Fam y u (θ y) := by sorry

end BOLDSelect.Balance
