-- Prove2me | Theorems.hex_72.hex_64.Thm_Kyprianou_Ch09_Games_sourceBVActualFiniteMeanSlopeV1
-- name    : Kyprianou.Ch09.Games.sourceBVActualFiniteMeanSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T00:21:20.137593+00:00
-- url     : https://prove2.me/theorems/726405e6-9953-5da6-a4b3-7202a7e86064
-- title:
--   Finite right cumulant slope of the bounded-variation source
-- statement:
--   Compute the actual mean from drift minus expected loss and convert its right exponential derivative into the right cumulant derivative.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope


open MeasureTheory Set Filter Topology Kyprianou.Ch09.B1 Kyprianou.Ch08.StageB
open scoped NNReal Topology
set_option autoImplicit false

/-- At a positive finite right slope, replacing the exponential increment
by its logarithmic exponent leaves the slope unchanged. -/

theorem Kyprianou.Ch09.Games.sourceBVActualFiniteMeanSlopeV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (J : Measure ℝ)
    (hBV : IsBVNegativeLevy P X ψ d S J) (hS : Integrable (S 1) P)
    (hμ : (∫ w, S 1 w ∂P) < d) :
    ψ 0 = 0 ∧ HasPositiveFiniteRightPsiSlope ψ (d - ∫ w, S 1 w ∂P) := by sorry
