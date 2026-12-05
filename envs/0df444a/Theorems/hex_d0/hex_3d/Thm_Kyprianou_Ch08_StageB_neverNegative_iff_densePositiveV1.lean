-- Prove2me | Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
-- name    : Kyprianou.Ch08.StageB.neverNegative_iff_densePositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:05:01.683995+00:00
-- url     : https://prove2.me/theorems/d03d7dda-dcb8-55de-ad96-f9f472993433
-- title:
--   Strict negative visits can be detected on dense positive times
-- statement:
--   Strict negative visits can be detected on dense positive times.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_43.hex_69.Thm_Kyprianou_Ch08_StageB_strictUpperCrossingDetectedOnDenseTimesV1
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

theorem Kyprianou.Ch08.StageB.neverNegative_iff_densePositiveV1 {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (w : Ω) (S : Set ℝ≥0) (hS : Dense S)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    NeverNegative X x w ↔ ∀ j : {u : S // 0 < u.1}, 0 ≤ x + X j.1.1 w := by sorry
