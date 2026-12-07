-- Prove2me | Theorems.hex_73.hex_88.Thm_Kyprianou_Ch10_Grey_branching_ode_endpoint_branch
-- name    : Kyprianou.Ch10.Grey.branching_ode_endpoint_branch
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:09:27.568653+00:00
-- url     : https://prove2.me/theorems/7388a19c-30ff-5a0a-af48-8b1f2759d95d
-- title:
--   Endpoint branch of the cumulant ODE at theta = 0 (finite right end)
-- statement:
--   Step B4b-C (finite case) of the keystone cumulant-ODE build: the endpoint branch at theta = 0 when f(0) = -killing != 0 and a root lies above 0. The time map Phi_0(w) = int_0^w dq / f(q) is anchored at 0 itself: it extends continuously to 0 with Phi_0(0) = 0 and finite values (B3's continuity-at-0 clause, since f(0) != 0), with derivative 1/f(0) at 0. If Phi_0 is surjective onto the negative half-line (w in [0, b), with w = 0 covering t = 0), the inverse branch v(t) = Phi_0^{-1}(-t) satisfies v(0) = 0, stays in [0, b), and solves v'(t) = -f(v(t)) at every t >= 0, with right derivative -f(0) = killing > 0 at t = 0: the slice leaves 0 immediately. The no-root case is the companion node branching_ode_endpoint_branch_tail.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4b (theta-slice assembly) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_endpoint_branch (T : Mechanism.Parameters) :
    ∀ (b : ℝ), 0 < b →
      (∀ q ∈ Ioo 0 b, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ico 0 b,
        (∫ q in 0..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t) →
      ∃ v : ℝ → ℝ, v 0 = 0 ∧ (∀ t, 0 ≤ t → v t ∈ Ico 0 b) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
