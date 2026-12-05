-- Prove2me | Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
-- name    : Kyprianou.Ch08.StageB.lastExitShifted_le_iff_futureNonnegativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:04:30.193426+00:00
-- url     : https://prove2.me/theorems/66e644ef-4f97-5ba1-a909-2e6c1bf46aa4
-- title:
--   The last exit is at most t exactly when all later states are nonnegative
-- statement:
--   The last exit is at most t exactly when all later states are nonnegative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.lastExitShifted_le_iff_futureNonnegativeV1 {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (y : ℝ) (w : Ω) (t : ℝ≥0) :
    lastExitShifted X y w ≤ (t : WithTop ℝ≥0) ↔
      ∀ s : ℝ≥0, 0 < s → 0 ≤ y + X (t+s) w := by sorry
