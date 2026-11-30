-- Prove2me | Theorems.hex_a5.hex_24.Thm_AvramDividend_Classical_avram_wave5_03b_actual_bounded_predictable_weight_generator_negative_mark_L1_tail
-- name    : AvramDividend.Classical.avram_wave5_03b_actual_bounded_predictable_weight_generator_negative_mark_L1_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T17:43:44.942657+00:00
-- url     : https://prove2.me/theorems/a5242e78-68c1-4d1d-9d7f-5c5239c5aecc
-- title:
--   Original stopped source nonlinear generator negative-jump drift tails vanish in physical L1 under bounded predictable discount
-- statement:
--   On the actual finite-horizon time multiplied by original source probability P, for adapted controlled prepayment reserve and inclusive ruin stopping, the L1 physical mass of the full negative-mark nonlinear source generator drift over shrinking antitone measurable bands converges to zero after multiplication by any predictable discount ρ in [0,1]. Uses the canonically Proved source-specific original P generator L1 tail, not an abstract Poisson process and not an unproved stochastic isometry.
-- source:
--   Proved 8e843521 original source nonlinear generator L1 signed drift negative band Tendsto; Mathlib enorm_mul, ENNReal.ofReal_le_ofReal, lintegral_mono and tendsto squeeze.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_8e.hex_84.Thm_AvramDividend_Classical_avram_wave5_03b_actual_finite_horizon_negative_C2_generator_signed_drift_L1_tendsto_zero

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave5_03b_actual_bounded_predictable_weight_generator_negative_mark_L1_tail
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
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
      ‖ρ p * (∫ z in B n, JG (p,z) ∂X.ν)‖ₑ ∂
      (((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P)
      atTop (𝓝 0) := by sorry
