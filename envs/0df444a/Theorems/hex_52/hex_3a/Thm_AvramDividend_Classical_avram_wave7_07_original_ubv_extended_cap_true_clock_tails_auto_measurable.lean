-- Prove2me | Theorems.hex_52.hex_3a.Thm_AvramDividend_Classical_avram_wave7_07_original_ubv_extended_cap_true_clock_tails_auto_measurable
-- name    : AvramDividend.Classical.avram_wave7_07_original_ubv_extended_cap_true_clock_tails_auto_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T23:46:59.387457+00:00
-- url     : https://prove2.me/theorems/523a32db-8e68-451a-a2db-430b74ddd63f
-- title:
--   Original UBV extended-cap true-clock negative generator L1 tails with automatic Borel measurability
-- statement:
--   For W7-08 original extended-real cap smoothness and a finite real reserve cutoff R below C, all shrinking negative source generator Borel mark tails vanish in L1 on the true predictable clock without separately assuming mark-integral measurability. Compose exact source C² cap restriction and automatic original true-clock tail theorem.
-- source:
--   W7-07 source-faithful final true-clock negative-generator limit for W7-08 compensated stopped Ito verification.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_45.hex_cd.Thm_AvramDividend_Classical_avram_wave7_07_original_true_clock_negative_generator_tails_auto_measurable
import Theorems.hex_f4.hex_c8.Thm_AvramDividend_Classical_avram_wave7_07_ubv_extended_cap_local_C2_restrict

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave7_07_original_ubv_extended_cap_true_clock_tails_auto_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (R u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < R)
    (hRcap : ENNReal.ofReal R < C)
    (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤)
    (hμclock : ∀ A : Set (ℝ≥0 × Ω),
      MeasurableSet[𝓕.rightCont.predictable] A →
      μ A =
        ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map
          Real.toNNReal).prod P) A)
    (B : ℕ → Set ℝ)
    (hBm : ∀ n, MeasurableSet (B n))
    (hBneg : ∀ n, B n ⊆ Iio (0 : ℝ))
    (hBanti : Antitone B) (hBempty : (⋂ n, B n) = ∅)
    (ρ : ℝ≥0 × Ω → ℝ)
    (hρm : Measurable[𝓕.rightCont.predictable] ρ)
    (hρ : ∀ p, 0 ≤ ρ p ∧ ρ p ≤ 1) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    Tendsto (fun n : ℕ => ∫⁻ p : ℝ≥0 × Ω,
      ‖ρ p * (∫ z in B n, JG (p,z) ∂X.ν)‖ₑ ∂μ)
      atTop (𝓝 0) := by sorry
