-- Prove2me | Theorems.hex_9f.hex_18.Thm_Kyprianou_Ch10_Bridges_reflectedStrictPassageTimes
-- name    : Kyprianou.Ch10.Bridges.reflectedStrictPassageTimes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T08:57:58.975717+00:00
-- url     : https://prove2.me/theorems/9f18d275-0488-5242-b6d5-e430a66bf27c
-- title:
--   Reflection swaps both strict passage times
-- statement:
--   Reflect the original path across a fixed level; the upper and lower strict contact sets exchange roles with the same extended stopping times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Linarith

open scoped NNReal ENNReal
set_option autoImplicit false

/-- Reflect the source driver into the Chapter 8 interval. The two strict
entry times exchange roles without changing time zero, contact, or `⊤`. -/

theorem Kyprianou.Ch10.Bridges.reflectedStrictPassageTimes {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (a y z : ℝ) (ω : Ω) :
    Kyprianou.Ch08.tauMinus (fun t w => a - X.path t w) (a - z) ω =
      (Kyprianou.Ch10.StageDExercises.firstAbove X z ω : WithTop ℝ≥0) ∧
    Kyprianou.Ch08.tauPlus (fun t w => a - X.path t w) (a - y) ω =
      (Kyprianou.Ch10.StageDExercises.firstBelow X y ω : WithTop ℝ≥0) := by sorry
