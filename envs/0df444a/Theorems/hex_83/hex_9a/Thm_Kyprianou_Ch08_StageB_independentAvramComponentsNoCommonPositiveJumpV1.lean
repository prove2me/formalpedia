-- Prove2me | Theorems.hex_83.hex_9a.Thm_Kyprianou_Ch08_StageB_independentAvramComponentsNoCommonPositiveJumpV1
-- name    : Kyprianou.Ch08.StageB.independentAvramComponentsNoCommonPositiveJumpV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:50:28.192483+00:00
-- url     : https://prove2.me/theorems/839a4ed1-1d6e-5c2e-845c-e7a43550cebd
-- title:
--   Independent Avram Components No Common Positive Jump
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1
import Theorems.hex_41.hex_7d.Thm_AvramDividend_Classical_avram_wave7_01_two_sign_cadlag_measurable_candidate_time_enumeration
import Theorems.hex_b4.hex_40.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae
import Theorems.hex_8c.hex_a3.Thm_Kyprianou_Ch08_StageB_independentCountableClocksAvoidFixedTimeNullEventsV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.independentAvramComponentsNoCommonPositiveJumpV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (n : ℕ)
    (X : Fin n → AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hI : iIndepFun (fun i w t => (X i).X t w) P) :
    ∀ᵐ w ∂P, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ≥0, 0 < t →
      (X i).X t w - Function.leftLim (fun u => (X i).X u w) t ≠ 0 →
      (X j).X t w - Function.leftLim (fun u => (X j).X u w) t = 0 := by sorry
