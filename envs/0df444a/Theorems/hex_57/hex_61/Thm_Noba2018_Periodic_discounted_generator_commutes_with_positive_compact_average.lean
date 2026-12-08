-- Prove2me | Theorems.hex_57.hex_61.Thm_Noba2018_Periodic_discounted_generator_commutes_with_positive_compact_average
-- name    : Noba2018.Periodic.discounted_generator_commutes_with_positive_compact_average
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:43.093477+00:00
-- url     : https://prove2.me/theorems/57616499-2999-5c9a-9481-c02b884136b8
-- title:
--   discounted generator commutes with positive compact average
-- statement:
--   Commute the discounted generator with compact positive averaging by Fubini, and commute its derivative terms.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_f6.hex_36.Thm_Noba2018_Periodic_averaged_generator_jump_integrable_on_product
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
import Theorems.hex_80.hex_57.Thm_Noba2018_Periodic_second_deriv_positive_compact_average
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- Translated bounded-continuous-halfline, zero-negative test values are
integrable against every compactly supported finite shift law. -/
private theorem integrable_shifted_of_zero_negative
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let R := max 0 (x+b)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable) B
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hB _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hZero _ (lt_of_not_ge h),hB0]

/-- A positive translation of a compactly supported probability sees only
the continuous part of the test; no regularity is asked outside (0,∞). -/
private theorem integrable_shifted_of_positive_compact_support
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let g := (Ioi (0 : ℝ)).piecewise f (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  have he : (fun s => f (x+s)) =ᵐ[μ] (fun s => g (x+s)) := by
    filter_upwards [hμ] with s hs
    have H : 0 < x+s := hx.trans_le (add_le_add_right hs.1 x)
    simp [g,H]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Icc (x+a) (x+b) ⊆ Ioi (0 : ℝ) from fun s hs => hx.trans_le hs.1))
  apply Integrable.of_bound ((hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable.congr he.symm) C
  filter_upwards [hμ] with s hs
  exact hC _ ⟨add_le_add_right hs.1 x,add_le_add_right hs.2 x⟩

/-- Fubini exchange for the jump portion of the one-sided averaged Lévy
generator. The substantive domination premise is joint integrability of
the actual jump residual over the shift law and negative jump measure. -/
private theorem jump_generator_integrable_and_commutes_with_average
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite (ν.restrict (Iio (0 : ℝ)))]
    (f g : ℝ → ℝ) (x : ℝ) (hg : ∀ y, g y = ∫ s, f (y+s) ∂μ)
    (hd : deriv g x = ∫ s, deriv f (x+s) ∂μ)
    (hfi : ∀ y, Integrable (fun s => f (y+s)) μ)
    (hdi : Integrable (fun s => deriv f (x+s)) μ)
    (hJ : Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2)
      (μ.prod (ν.restrict (Iio (0 : ℝ))))) :
    IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand g x) (Iio (0 : ℝ)) ν ∧
    (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g x z ∂ν) =
      ∫ s, ∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f (x+s) z ∂ν ∂μ := by
  let J := fun s z => SpectrallyNegativeLevy.generatorIntegrand f (x+s) z
  have he (z : ℝ) :
      SpectrallyNegativeLevy.generatorIntegrand g x z = ∫ s, J s z ∂μ := by
    let B := z * (Ioo (-1 : ℝ) 1).indicator 1 z
    have H (s : ℝ) : J s z = f (x+z+s)-f (x+s)-deriv f (x+s)*B := by
      unfold J SpectrallyNegativeLevy.generatorIntegrand B
      ring_nf
    have hs :
        (∫ s, f (x+z+s)-f (x+s)-deriv f (x+s)*B ∂μ) =
          ((∫ s, f (x+z+s) ∂μ)-(∫ s, f (x+s) ∂μ)) -
            (∫ s, deriv f (x+s) ∂μ)*B := by
      have hh := integral_sub ((hfi (x+z)).sub (hfi x)) (hdi.mul_const B)
      simpa only [Pi.sub_apply,integral_sub (hfi (x+z)) (hfi x),integral_mul_const] using hh
    simp_rw [H,hs]
    unfold SpectrallyNegativeLevy.generatorIntegrand B
    rw [hg (x+z),hg x,hd]
    ring
  constructor
  · have H := hJ.integral_prod_right
    change Integrable (fun z => ∫ s, J s z ∂μ) (ν.restrict (Iio (0 : ℝ))) at H
    exact H.congr (ae_of_all _ fun z => (he z).symm)
  · simp_rw [he]
    exact (integral_integral_swap (f := J) hJ).symm

/-- Analytic one-sided generator commutation. The original C¹ BV or C² UBV
hypothesis is enough; no smoothness at the zero boundary is needed. -/

theorem Noba2018.Periodic.discounted_generator_commutes_with_positive_compact_average {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x q : ℝ)
    (hab : a ≤ b) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f)
    (g : ℝ → ℝ) (hg : ∀ y, g y = ∫ s, f (y+s) ∂μ) :
    L.GeneratorIntegrable g x ∧ Integrable (fun s => discountedGenerator L q f (x+s)) μ ∧
      discountedGenerator L q g x = ∫ s, discountedGenerator L q f (x+s) ∂μ := by sorry
