-- Prove2me | Theorems.hex_d1.hex_27.Thm_AvramDividend_Classical_avram_wave6_04_actual_source_bounded_predictable_weighted_negative_generator_L1_on_true_clock
-- name    : AvramDividend.Classical.avram_wave6_04_actual_source_bounded_predictable_weighted_negative_generator_L1_on_true_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T10:36:22.516112+00:00
-- url     : https://prove2.me/theorems/d1275dcf-6c7a-42a8-a4a2-8583d46625d1
-- title:
--   Bounded predictable discount preserves actual-source ruin-stopped negative generator drift L1
-- statement:
--   The genuine X.ν full negative Lévy generator drift evaluated at the controlled predictable prepayment surplus Y(s-) before original ruinTime and restricted to C2 interior is integrable against the true physical predictable source clock, even after multiplication by an arbitrary predictable real discount rho with norm at most 1. Uses the already Proved source generator clock L1 and bounded multiplication, with no generic clock jump-compensation assertion. Applicable to Chat 06 stopped discounted formula when its multiplier has been shown predictable.
-- source:
--   Wave6 Chat04 source weighted L1 from original full signed generator integrability and MeasureTheory.Integrable.bdd_mul.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_18.hex_af.Thm_AvramDividend_Classical_avram_wave6_04_true_source_physical_predictable_clock_generator_drift_integrable

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Actual original source ruin-stopped generator drift is Bochner L¹ on the
predictable physical clock, with only setwise physical-time compensation. -/

theorem AvramDividend.Classical.avram_wave6_04_actual_source_bounded_predictable_weighted_negative_generator_L1_on_true_clock
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (ρ : ℝ≥0 × Ω → ℝ)
    (hρm : Measurable[𝓕.rightCont.predictable] ρ)
    (hρbound : ∀ p, ‖ρ p‖ ≤ (1 : ℝ))
    (hμclock : ∀ A : Set (ℝ≥0 × Ω),
      MeasurableSet[𝓕.rightCont.predictable] A →
      μ A =
        ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map
          Real.toNNReal).prod P) A) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    Integrable (fun p : ℝ≥0 × Ω =>
      ρ p * (∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν)) μ := by sorry
