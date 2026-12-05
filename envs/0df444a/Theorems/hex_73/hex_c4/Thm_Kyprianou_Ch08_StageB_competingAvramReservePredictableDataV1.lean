-- Prove2me | Theorems.hex_73.hex_c4.Thm_Kyprianou_Ch08_StageB_competingAvramReservePredictableDataV1
-- name    : Kyprianou.Ch08.StageB.competingAvramReservePredictableDataV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:11.051896+00:00
-- url     : https://prove2.me/theorems/73c49597-9e0b-5adf-b116-d0190ddd47ff
-- title:
--   Competing Avram Reserve Predictable Data
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.competingAvramReservePredictableDataV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (n : ℕ) (B : Fin n → SpectrallyNegativeLevy P F)
    (x : ℝ) :
    let Y := fun t w => x + ∑ i, (B i).X t w
    let L := fun p : ℝ≥0 × Ω => Function.leftLim (fun t => Y t p.2) p.1
    let τ := tauMinus Y 0
    Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2) ∧
    Measurable[F.rightCont.predictable] L ∧ Measurable τ ∧
    MeasurableSet[F.rightCont.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} ∧
    (∀ w : Ω, {t : ℝ≥0 | ¬ ContinuousAt (fun s => Y s w) t}.Countable) ∧
    (∀ (w : Ω) (t : ℝ≥0), 0 < t →
      Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 (L (t,w)))) := by sorry
