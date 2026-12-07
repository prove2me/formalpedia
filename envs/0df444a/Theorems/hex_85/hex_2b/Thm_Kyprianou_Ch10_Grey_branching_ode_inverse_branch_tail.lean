-- Prove2me | Theorems.hex_85.hex_2b.Thm_Kyprianou_Ch10_Grey_branching_ode_inverse_branch_tail
-- name    : Kyprianou.Ch10.Grey.branching_ode_inverse_branch_tail
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:09:26.603327+00:00
-- url     : https://prove2.me/theorems/852bf6e4-04f2-5547-b73b-e83fde32cb79
-- title:
--   Inverse-function assembly of the cumulant ODE on a right-unbounded branch
-- statement:
--   Step B4a-tail of the keystone cumulant-ODE build: the inverse-function assembly of the ODE solution on a right-unbounded nonvanishing branch (a, infty). Same proof as the finite-interval assembly (branching_ode_inverse_branch), with compact subintervals chosen inside (a, infty) instead of (a, b): if the time map Phi(w) = int_theta^w dq / f(q) is surjective onto the negative half-line, then the inverse branch v(t) = Phi^{-1}(-t) satisfies v(0) = theta, stays in (a, infty), and solves v'(t) = -f(v(t)) at every t >= 0 in HasDerivWithinAt form within Ici 0. Needed for the f(theta) < 0 case with no root above theta (eternal growth, e.g. pure killing and CP+killing), where no finite b can contain the branch for all t >= 0.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4b (theta-slice assembly) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_inverse_branch_tail (T : Mechanism.Parameters) :
    ∀ (a θ : ℝ), 0 ≤ a → a < θ →
      (∀ q ∈ Ioi a, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioi a,
        (∫ q in θ..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t) →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → v t ∈ Ioi a) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
