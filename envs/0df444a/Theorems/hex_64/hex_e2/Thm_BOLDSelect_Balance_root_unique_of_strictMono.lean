-- Prove2me | Theorems.hex_64.hex_e2.Thm_BOLDSelect_Balance_root_unique_of_strictMono
-- name    : BOLDSelect.Balance.root_unique_of_strictMono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:30:45.740271+00:00
-- url     : https://prove2.me/theorems/64e282d5-415e-5c24-bb55-500948c5b07b
-- title:
--   Uniqueness of the solution $u^n_{x,y}$ of (10) under strict convexity
-- statement:
--   This is the uniqueness of the solution $u^n_{x,y}$ of equation (10), under strict convexity of the rate functions on the relevant segment.
--
--   Assume the standing parameter-space convention, and let $x,y$ be alternatives with plug-in means $\theta_x\in\Theta_x$, $\theta_y\in\Theta_y$ and sample sizes $N_x,N_y\ge0$, not both zero. Suppose $u\mapsto D_x(u;\theta_x)$ and $u\mapsto D_y(u;\theta_y)$ are strictly increasing on the segment $[\theta_x\wedge\theta_y,\ \theta_x\vee\theta_y]$, i.e. $I_x(\cdot;\theta_x)$ and $I_y(\cdot;\theta_y)$ are strictly convex there. If $u$ lies in this segment and solves
--
--   $$
--   N_xD_x(u;\theta_x)+N_yD_y(u;\theta_y)=0, \tag{10}
--   $$
--
--   then $u=u^n_{x,y}$, the solution of (10) used in the definitions of $\Gamma^n_{x,y}$ (11) and of the test (12).
--
--   The source asserts that (10) and (4) have a unique solution (p. 3371, "the infimum in (4) is achieved at a unique u"; p. 3371, "the solution to (10), which we denote by $u^n_{xy}$"). This theorem gives a sufficient condition. Without strict convexity uniqueness can fail, because a rate function may be affine on part of the segment.
--
--   **Formalization Note** $u^n_{x,y}$ is `root Fam N θ x y`, a choice among the solutions of (10) in the segment, which exist by the convention; strict monotonicity is assumed only on the segment `uIcc (θ x) (θ y)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3371 (unique minimizer in (4)) and §3 equation (10), p. 3371. Strict convexity on the segment is an added hypothesis.

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem root_unique_of_strictMono {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) (hN : 0 < N x ∨ 0 < N y)
    (hSx : ∀ u ∈ uIcc (θ x) (θ y), ∀ v ∈ uIcc (θ x) (θ y), u < v →
      rateD Fam x u (θ x) < rateD Fam x v (θ x))
    (hSy : ∀ u ∈ uIcc (θ x) (θ y), ∀ v ∈ uIcc (θ x) (θ y), u < v →
      rateD Fam y u (θ y) < rateD Fam y v (θ y))
    (u : ℝ) (hu : u ∈ uIcc (θ x) (θ y))
    (heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0) :
    u = root Fam N θ x y := by sorry

end BOLDSelect.Balance
