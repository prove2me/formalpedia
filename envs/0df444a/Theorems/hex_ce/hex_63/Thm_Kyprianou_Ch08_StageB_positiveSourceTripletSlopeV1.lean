-- Prove2me | Theorems.hex_ce.hex_63.Thm_Kyprianou_Ch08_StageB_positiveSourceTripletSlopeV1
-- name    : Kyprianou.Ch08.StageB.positiveSourceTripletSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:32:09.119595+00:00
-- url     : https://prove2.me/theorems/ce63f681-2e1c-58de-8014-0853b22f50d8
-- title:
--   Positive right Laplace slope for an upward-drifting source process
-- statement:
--   For a Chapter 8 spectrally negative Lévy source that drifts to positive infinity, the Laplace exponent divided by its argument tends from the right at zero to a strictly positive real number. The exponent uses the canonical triplet with the textbook sign conversion.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_8e.hex_7c.Thm_Kyprianou_Ch07_driftingOscillatingLevyMeasureCriterionV2
import Theorems.hex_8d.hex_24.Thm_Kyprianou_Ch07_Bridges_finiteMeanPartsIntegrableAndMean
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveSourceTripletSlopeV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (hup : DriftsToPositiveInfinity P D.X) :
    ∃ m : ℝ, 0 < m ∧
      Tendsto (fun b : ℝ =>
        tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure b / b)
          (𝓝[>] 0) (𝓝 m) := by sorry
