-- Prove2me | Theorems.hex_d2.hex_f1.Thm_Kyprianou_Ch08_StageB_actualMarkedClockPredictableSetCompensationV1
-- name    : Kyprianou.Ch08.StageB.actualMarkedClockPredictableSetCompensationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:15.972761+00:00
-- url     : https://prove2.me/theorems/d2f1514d-0feb-56b7-ae65-946d902cf7ec
-- title:
--   Actual Marked Clock Predictable Set Compensation
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
import Theorems.hex_d2.hex_5f.Thm_Kyprianou_Ch08_StageB_actualFiniteHorizonMarkedCompensationAmbientV1
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualMarkedClockPredictableSetCompensationV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    [SFinite X.ν] (E : Set ((ℝ≥0 × Ω) × ℝ))
    (hE : MeasurableSet[F.rightCont.predictable.prod inferInstance] E) :
    let Z := fun t w => X.X t w - Function.leftLim (fun u => X.X u w) t
    let N := fun w => (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map
      (fun t => (t, Z t w))
    (∫⁻ w, N w {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E} ∂P) =
      ∫⁻ t, ∫⁻ w, X.ν {z : ℝ | ((t,w),z) ∈ E} ∂P ∂positiveTimeLebesgue := by sorry
