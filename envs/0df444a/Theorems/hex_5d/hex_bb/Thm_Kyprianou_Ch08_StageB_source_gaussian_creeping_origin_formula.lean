-- Prove2me | Theorems.hex_5d.hex_bb.Thm_Kyprianou_Ch08_StageB_source_gaussian_creeping_origin_formula
-- name    : Kyprianou.Ch08.StageB.source_gaussian_creeping_origin_formula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:30:58.481701+00:00
-- url     : https://prove2.me/theorems/5dbb334a-bbca-5035-b7c0-8ddcf23d86db
-- title:
--   Exercise 8.6: Gaussian downward passage at the starting level
-- statement:
--   With positive Gaussian variance, the first strict downward entrance at the starting level has time zero almost surely, so the probability of contact with that level at the passage time is one. The Gaussian creeping formula at this level uses the right derivative of the zero-scale function, not its two-sided derivative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
import Theorems.hex_ef.hex_92.Thm_Kyprianou_Ch08_StageB_source_exercise8_5_v3
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch06

open Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.source_gaussian_creeping_origin_formula {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hσ : 0 < D.gaussianCoefficient ^ 2) :
    HasDerivWithinAt (W 0) (derivWithin (W 0) (Ici 0) 0) (Ici 0) 0 ∧
    (P {ω | postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0}).toReal =
      D.gaussianCoefficient ^ 2 / 2 *
        (derivWithin (W 0) (Ici 0) 0 - Phi ψ 0 * W 0 0) := by sorry
