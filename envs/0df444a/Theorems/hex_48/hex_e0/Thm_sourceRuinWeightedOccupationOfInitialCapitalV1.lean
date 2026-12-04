-- Prove2me | Theorems.hex_48.hex_e0.Thm_sourceRuinWeightedOccupationOfInitialCapitalV1
-- name    : sourceRuinWeightedOccupationOfInitialCapitalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:03:10.743144+00:00
-- url     : https://prove2.me/theorems/48e0b0e1-d008-5d71-93e8-a4bc8a979eb6
-- title:
--   Weighted killed occupation above initial capital for a spectrally positive source process
-- statement:
--   For any spectrally positive process of negative finite mean, integrate its Lévy jump tail up to strict passage and above the pre-ruin deficit threshold. The result is the shifted integrated tail times the survival probability divided by the absolute mean, on the original sample space.
-- source:
--   Kyprianou (2006), Chapter 7, supporting lemma for the exact heavy-tail ruin rectangle in Theorem 7.16(ii).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_4a.hex_ad.Thm_Kyprianou_Ch08_StageB_p2m88_halfline_occupation_set_identity
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_c1.hex_0a.Thm_reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1
import Theorems.hex_9d.hex_22.Thm_positiveMeanHalflineKilledOccupationAboveStartV1
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open MeasureTheory Set Filter
open scoped ENNReal
open Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem sourceRuinWeightedOccupationOfInitialCapitalV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b s Pi)
    (hSpec : Pi (Iio 0) = 0) (hInt : Integrable (X 1) P) (hNeg : (∫ w, X 1 w ∂P) < 0)
    (x a z : ℝ) (hx : 0 < x) (hz : 0 < z) :
    (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
      if ((Real.toNNReal u : NNReal) : WithTop NNReal) < firstEntranceTime X 0 (Ioi x) w ∧
          x+z < x-X u.toNNReal w then Pi (Ioi (x-X u.toNNReal w+a)) else 0 ∂volume ∂P) =
      ENNReal.ofReal ((1 - (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) /
        |∫ w, X 1 w ∂P|) * ∫⁻ v : ℝ in Ioi (x+a+z), Pi (Ioi v) ∂volume := by sorry
