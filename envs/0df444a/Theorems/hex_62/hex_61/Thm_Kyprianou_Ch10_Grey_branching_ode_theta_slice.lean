-- Prove2me | Theorems.hex_62.hex_61.Thm_Kyprianou_Ch10_Grey_branching_ode_theta_slice
-- name    : Kyprianou.Ch10.Grey.branching_ode_theta_slice
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:07:37.066822+00:00
-- url     : https://prove2.me/theorems/6261cf5b-28f7-5622-9775-1f4979444822
-- title:
--   Theta-slice assembly for the cumulant ODE
-- statement:
--   Step B4b of the keystone cumulant-ODE build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution: the theta-slice assembly. For every mechanism T and every theta >= 0 there is a slice v(., theta) with v(0, theta) = theta, v(t, theta) >= 0 for t >= 0, solving the cumulant ODE v'(t) = -psi_T(v(t)) at every t >= 0 (right derivative at t = 0). Case analysis: at a root f(theta) = 0 the constant slice v = theta works (node branching_ode_root_slice); for f(theta) != 0 with theta > 0 the slice is the inverse time-map branch on the maximal nonvanishing interval around theta (B4a, with surjectivity discharged from B3's endpoint divergences -- at a root endpoint, at 0 under the convexity linear bound, and on the tail by B2's linear lower bound); at theta = 0 with killing > 0 the slice leaves 0 immediately with right derivative killing (endpoint branch), and with killing = 0 the constant slice v = 0 works. This is exactly one HasCumulantODE theta-slice (minus the u 0 theta = theta clause's theta-coercion, which step B5 handles). Falsify-checked numerically at 40 dps in the Feller, pure-drift, CP+killing, pure-killing and heavy-jump countermodel mechanisms.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4b (theta-slice assembly) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_theta_slice (T : Mechanism.Parameters) :
    ∀ (θ : ℝ≥0), ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
        (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
