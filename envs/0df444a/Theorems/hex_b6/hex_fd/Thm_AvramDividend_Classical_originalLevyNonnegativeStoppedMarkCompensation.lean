-- Prove2me | Theorems.hex_b6.hex_fd.Thm_AvramDividend_Classical_originalLevyNonnegativeStoppedMarkCompensation
-- name    : AvramDividend.Classical.originalLevyNonnegativeStoppedMarkCompensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:00:34.370578+00:00
-- url     : https://prove2.me/theorems/b6fdccb5-7bde-5a63-aab6-801ad52e8721
-- title:
--   Actual Lévy jump compensation for nonnegative predictable weights
-- statement:
--   For the intrinsic marked jumps of the original spectrally negative Lévy process, the expected nonnegative predictable jump reward up to a deterministic time horizon equals integration against the predictable version of physical time, sample probability and the negative-jump Lévy measure. The jump measure is the genuine left-limit jump count, not an auxiliary Poisson model.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_e0.hex_83.Thm_AvramDividend_Classical_avram_twoagentA_original_allnu_full_horizon_physical_marked_compensator_equality
import Theorems.hex_a3.hex_48.Thm_AvramDividend_Classical_avram_a99_original_measurable_physical_marked_jump_measure_dirac_enumeration_20261114
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The intrinsic right-continuous-filtration compensator at a finite horizon,
    expressed directly as a nonnegative kernel identity on actual jumps. -/

theorem AvramDividend.Classical.originalLevyNonnegativeStoppedMarkCompensation {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : AvramDividend.Classical.SpectrallyNegativeLevy P F) (T : ℝ≥0) :
    let sP : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) :=
      F.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun w =>
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t w -
        Function.leftLim (fun u : ℝ≥0 => X.X u w) t ≠ 0}).map
        (fun t => (t, X.X t w - Function.leftLim (fun u : ℝ≥0 => X.X u w) t)))
    ∃ μ : @Measure (ℝ≥0 × Ω) F.rightCont.predictable,
      μ univ < ⊤ ∧
      (∀ E : Set (ℝ≥0 × Ω), MeasurableSet[F.rightCont.predictable] E →
        μ E = ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) E) ∧
      ∀ (g : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞), Measurable[sP] g →
        (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ), g ((p.1,w),p.2) ∂(NX w) ∂P) =
          @lintegral ((ℝ≥0 × Ω) × ℝ) sP
            (letI : MeasurableSpace (ℝ≥0 × Ω) := F.rightCont.predictable
             μ.prod (X.ν.restrict (Iio 0))) g := by sorry
