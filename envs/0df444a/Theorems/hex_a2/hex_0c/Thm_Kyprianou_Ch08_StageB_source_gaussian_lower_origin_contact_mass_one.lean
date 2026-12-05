-- Prove2me | Theorems.hex_a2.hex_0c.Thm_Kyprianou_Ch08_StageB_source_gaussian_lower_origin_contact_mass_one
-- name    : Kyprianou.Ch08.StageB.source_gaussian_lower_origin_contact_mass_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:19:01.621239+00:00
-- url     : https://prove2.me/theorems/a20cbca8-9556-5006-b09a-40fa5416c300
-- title:
--   Gaussian strict lower passage at the origin is a contact almost surely
-- statement:
--   If the spectrally negative source has a strictly positive Gaussian coefficient, first strict passage below the starting level is immediate and its contact value is the origin with probability one.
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

/-- The Gaussian mass at level zero is one by lower regularity. This
only uses the measure-one form of regularity, not measurability of the
original, uncompleted event. -/

theorem Kyprianou.Ch08.StageB.source_gaussian_lower_origin_contact_mass_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hσ : 0 < D.gaussianCoefficient ^ 2) :
    (P {ω | postPassageValue D.X (tauMinus D.X 0 ω) ω = some 0}).toReal = 1 := by sorry
