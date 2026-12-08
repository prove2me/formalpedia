-- Prove2me | Theorems.hex_cc.hex_48.Thm_Noba2018_Periodic_Bridges_classicalSmoothRightAverage
-- name    : Noba2018.Periodic.Bridges.classicalSmoothRightAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:52:23.507329+00:00
-- url     : https://prove2.me/theorems/cc487523-d272-58dd-a9b5-4cda47a35fe9
-- title:
--   classicalSmoothRightAverage
-- statement:
--   Pass the exact bounded classical estimate through the smooth right regularization and cofinal stopping limits, without first moments or a Standing hypothesis.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_99.hex_7e.Thm_Noba2018_Periodic_smooth_one_sided_probability_average
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
import Theorems.hex_57.hex_61.Thm_Noba2018_Periodic_discounted_generator_commutes_with_positive_compact_average
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem truncatedContinuousHalfline (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ∀ t < 0, f t = 0) :
    Measurable f ∧ LocallyIntegrable f volume := by
  let G := fun x => f (max 0 x)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.max continuous_id).continuousOn
      (fun x _ => mem_Ici.2 (le_max_left _ _))
  have he : (Ici 0).indicator G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [G,h]
    · simp [h,hz x (lt_of_not_ge h)]
  rw [← he]
  exact ⟨hG.measurable.indicator measurableSet_Ici,
    hG.locallyIntegrable.indicator measurableSet_Ici⟩

private theorem integrableShiftOnCompact
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hfm : Measurable f) (hCont : ContinuousOn f (Ici 0))
    (hzero : ∀ y < 0, f y = 0) : Integrable (fun s => f (x+s)) μ := by
  let B := max 0 (x+b)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hC0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hfm.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hC _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hzero _ (lt_of_not_ge h),hC0]

/-- A positive, smooth compact shift average preserves the classical
generator sign and gradient constraint. No positive inspection rate or
integrable negative first moment is needed. -/

theorem Noba2018.Periodic.Bridges.classicalSmoothRightAverage (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (q ε : ℝ) (he : 0 < ε)
    (hf0 : ∀ t, 0 ≤ f t) (hfM : Monotone f) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0)) (hfS : KLP2012.SufficientlySmooth X f)
    (hfG : ∀ t > 0, discountedGenerator X q f t ≤ 0)
    (hf' : ∀ t > 0, 1 ≤ deriv f t) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ s ∂μ, s ∈ Icc ε (2*ε)) ∧ (∀ t, g t = ∫ s, f (t+s) ∂μ) ∧
      ContDiff ℝ 2 g ∧ Monotone g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t ≤ -(3*ε), g t = 0) ∧
      (∀ t ≥ 0, discountedGenerator X q g t ≤ 0) ∧ (∀ t ≥ 0, 1 ≤ deriv g t) := by sorry
