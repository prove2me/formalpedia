-- Prove2me | Theorems.hex_52.hex_d3.Thm_Kyprianou_Ch10_Exercise102Repair_strict_exit_event_iUnion
-- name    : Kyprianou.Ch10.Exercise102Repair.strict_exit_event_iUnion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:57:26.656798+00:00
-- url     : https://prove2.me/theorems/52d3fcd0-64cf-55cd-b5c0-8904472c65f5
-- title:
--   Finite upper barriers exhaust the strict lower-killed event
-- statement:
--   Compact-time path bounds imply every finite lower-surviving event is included under some finite upper barrier.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)

theorem Kyprianou.Ch10.Exercise102Repair.strict_exit_event_iUnion {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (a : ℝ) (t : Time) (B : Set ℝ)
    (hb : ∀ w, BddAbove ((fun s : Time => X.path s w) '' Icc (0 : Time) (t + 1))) :
    (⋃ n : ℕ, {w | (t : Mass) <
        min (Levy.firstStrictNegative X.path w) (firstAbove X (a + (n : ℝ)) w) ∧ X.path t w ∈ B}) =
      {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧ X.path t w ∈ B} := by sorry
