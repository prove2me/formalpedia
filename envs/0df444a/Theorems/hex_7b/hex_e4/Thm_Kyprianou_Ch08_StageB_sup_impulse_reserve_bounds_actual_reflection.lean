-- Prove2me | Theorems.hex_7b.hex_e4.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_bounds_actual_reflection
-- name    : Kyprianou.Ch08.StageB.sup_impulse_reserve_bounds_actual_reflection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:44:27.150945+00:00
-- url     : https://prove2.me/theorems/7be491b8-9378-56ce-b639-f119fa871100
-- title:
--   Strict-record impulse reserves bracket the same-path continuously reflected reserve
-- statement:
--   At every time on a right-continuous path bounded above on compact intervals, the strict-record dividend policy puts its reserve between the continuously reflected reserve and that reserve plus one impulse. Integer grid refinement can only lower the approximate reserve.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_a8.hex_63.Thm_Kyprianou_Ch08_StageB_barrier_grid_lags_reference_level_by_one_step
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal Topology

theorem Kyprianou.Ch08.StageB.sup_impulse_reserve_bounds_actual_reflection {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (x a d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) (h0 : X 0 ω = 0)
    (hrc : ∀ s : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Ici s) s)
    (hbdd : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω}) :
    ∀ t : ℝ≥0,
      a - reflectAtSup X x t ω ≤ supImpulseReserve X x a d t ω ∧
      supImpulseReserve X x a d t ω ≤ a - reflectAtSup X x t ω + d ∧
      ∀ k : ℕ, 0 < k →
        supImpulseReserve X x a d t ω ≤ supImpulseReserve X x a ((k : ℝ) * d) t ω := by sorry
