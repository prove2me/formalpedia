-- Prove2me | Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
-- name    : Kyprianou.Ch08.StageB.borelInfimumReflectedStateFromDenseSamplesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:17:17.939393+00:00
-- url     : https://prove2.me/theorems/6daf503c-951f-59bd-a211-6cfbdda5f4bf
-- title:
--   Measurable infimum-reflected state from countably many observations
-- statement:
--   For a nonnegative initial state, one measurable function of the time query and dense samples evaluates infimum reflection of every right-continuous path that is bounded below on compact intervals.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.borelInfimumReflectedStateFromDenseSamplesV1 (d : ℕ → ℝ≥0) (hd : DenseRange d) (x : ℝ) (hx : 0 ≤ x) :
    ∃ R : ℝ≥0 × (ℕ → ℝ) → ℝ, Measurable R ∧
      ∀ (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) →
        ∀ t, R (t, fun k => f (d k)) = reflectAtInf (fun s (_ : Unit) => f s) x t () := by sorry
