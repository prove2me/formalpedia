-- Prove2me | Theorems.hex_ab.hex_b0.Thm_Kyprianou_Ch08_StageB_sourceExercise84ReverseV1
-- name    : Kyprianou.Ch08.StageB.sourceExercise84ReverseV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:07:24.990178+00:00
-- url     : https://prove2.me/theorems/abb08df8-10a7-5793-b0cd-228f0dd24f79
-- title:
--   A C¹ zero-discount scale forces no negative jump atoms in bounded variation
-- statement:
--   For a spectrally negative bounded-variation source drifting to positive infinity, a continuously differentiable zero-discount scale at positive levels implies that its negative jump law is atomless.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_9d.hex_8e.Thm_Kyprianou_Ch08_StageB_sourceBVStrictlySubcriticalTailV1
import Theorems.hex_1c.hex_2c.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_ii_v3
import Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
import Theorems.hex_0f.hex_5c.Thm_Kyprianou_Ch08_StageB_descendingRenewalMeasureFiniteLaplaceV1
import Theorems.hex_5d.hex_9e.Thm_Kyprianou_Ch08_StageB_descendingRenewalSeriesBothTransformsV1
import Theorems.hex_2c.hex_86.Thm_Kyprianou_Ch08_StageB_positiveScaleMeasureDensityOfContDiffOneV1
import Theorems.hex_f5.hex_a6.Thm_Kyprianou_Ch08_StageB_geometricScaleRenewalStepV1
import Theorems.hex_7f.hex_df.Thm_Kyprianou_Ch08_StageB_kernelContinuousOfRenewalDensityEquationV1
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceExercise84ReverseV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hup : DriftsToPositiveInfinity P D.X)
    (hDiff : ContDiffOn ℝ 1 (W 0) (Ioi (0 : ℝ))) :
    HasAtomlessNegativeLevyMeasure D.triplet.levyMeasure := by sorry
