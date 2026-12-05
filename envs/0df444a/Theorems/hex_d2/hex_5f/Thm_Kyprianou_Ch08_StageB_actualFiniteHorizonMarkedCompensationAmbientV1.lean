-- Prove2me | Theorems.hex_d2.hex_5f.Thm_Kyprianou_Ch08_StageB_actualFiniteHorizonMarkedCompensationAmbientV1
-- name    : Kyprianou.Ch08.StageB.actualFiniteHorizonMarkedCompensationAmbientV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:42:42.713035+00:00
-- url     : https://prove2.me/theorems/d25f25b6-5d11-59c7-a21a-8afe568ba509
-- title:
--   Actual Finite Horizon Marked Compensation Ambient
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b6.hex_fd.Thm_AvramDividend_Classical_originalLevyNonnegativeStoppedMarkCompensation
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_1c.hex_08.Thm_Kyprianou_Ch08_StageB_markedProductIntegralOfClockAgreement
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualFiniteHorizonMarkedCompensationAmbientV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ}
    (X : AvramDividend.Classical.SpectrallyNegativeLevy P F) [SFinite X.ν]
    (T : ℝ≥0)
    (g : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)
    (hg : Measurable[F.rightCont.predictable.prod inferInstance] g) :
    let Λ := ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun w =>
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t w -
        Function.leftLim (fun u : ℝ≥0 => X.X u w) t ≠ 0}).map
        (fun t => (t, X.X t w - Function.leftLim (fun u : ℝ≥0 => X.X u w) t)))
    (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ), g ((p.1,w),p.2) ∂(NX w) ∂P) =
      ∫⁻ t in Iic T, ∫⁻ w, ∫⁻ z, g ((t,w),z) ∂X.ν ∂P ∂Λ := by sorry
