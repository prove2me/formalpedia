-- Prove2me | Theorems.hex_ce.hex_d2.Thm_LoeffenRenaud2010_Bridges_actual_universe_nonnegative_compensation
-- name    : LoeffenRenaud2010.Bridges.actual_universe_nonnegative_compensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:28:41.376598+00:00
-- url     : https://prove2.me/theorems/ced22c1b-2994-5b85-924a-af6e40888d17
-- title:
--   Nonnegative marked compensation holds on the original Lévy sample space
-- statement:
--   Apply the exact marked compensator identity and express it as a kernel integral on actual jumps.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The intrinsic right-continuous-filtration compensator at a finite horizon,
    expressed directly as a nonnegative kernel identity on actual jumps. -/

theorem LoeffenRenaud2010.Bridges.actual_universe_nonnegative_compensation {Ω : Type*} [m : MeasurableSpace Ω]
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
             μ.prod (X.ν.restrict (Iio 0))) g := by
  sorry
