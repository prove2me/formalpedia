-- Prove2me | Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
-- name    : Noba2018.Periodic.discounted_generator_continuous_on_smooth_local_band
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:44:36.803786+00:00
-- url     : https://prove2.me/theorems/c3f9fcdb-afd6-5e1f-8144-60c68eb9ad5e
-- title:
--   Discounted generator continuous on smooth local band
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem levy_quadratic_weight_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    Integrable (fun z : ℝ => min 1 (z^2)) L.ν := by
  refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 L.ν_integrable⟩
  intro z
  positivity

theorem continuous_capped_zero_left_bounded (g : ℝ → ℝ) (hg : Continuous g)
    (a R : ℝ) (hleft : ∀ y ≤ a, g y = 0) :
    ∃ B, 0 ≤ B ∧ ∀ y, ‖g (min y R)‖ ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc a R)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 M,le_max_left _ _, fun y => ?_⟩
  by_cases h : min y R ≤ a
  · rw [hleft _ h, norm_zero]
    exact le_max_left _ _
  · exact (hM _ ⟨(lt_of_not_ge h).le,min_le_right _ _⟩).trans (le_max_right _ _)

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.discounted_generator_continuous_on_smooth_local_band {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hzero : ∀ y ≤ -a, g y = 0) :
    ContinuousOn (discountedGenerator L q g) (Icc 0 R) := by sorry
