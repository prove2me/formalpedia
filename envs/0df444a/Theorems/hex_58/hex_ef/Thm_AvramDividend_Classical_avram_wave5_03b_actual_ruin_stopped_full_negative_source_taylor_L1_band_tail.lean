-- Prove2me | Theorems.hex_58.hex_ef.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_source_taylor_L1_band_tail
-- name    : AvramDividend.Classical.avram_wave5_03b_actual_ruin_stopped_full_negative_source_taylor_L1_band_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T09:54:17.293222+00:00
-- url     : https://prove2.me/theorems/58ef6b52-0f90-48bf-9854-08d02aa4f81a
-- title:
--   Vanishing full negative-mark L1 tail of actual controlled ruin-stopped Lévy nonlinear remainder
-- statement:
--   The nonlinear original-source Taylor correction, evaluated at the actual controlled prepayment reserve and inclusively stopped at ruin, has vanishing absolute predictable X.nu energy on every decreasing measurable sequence of negative-mark sets with empty intersection, for globally nonnegative monotone interior C2 w. This is a full negative-mark truncation and limit theorem, not a merely local near-zero bound and not an abstract Poisson replacement.
-- source:
--   04b source Taylor-generator identity e336f7e2, source monotone envelope c9a18a64, canonical integrable negative mark energy tail theorem avram_wave4_p1_integrable_mark_energy_tail_iInf_zero.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c9.hex_a1.Thm_AvramDividend_Classical_avram_wave4_p3_generator_integrand_uniform_monotone_C2_quadratic_bound
import Theorems.hex_e3.hex_36.Thm_AvramDividend_Classical_avram_wave5_03b_actual_source_taylor_generator_kernel_eq
import Theorems.hex_03.hex_13.Thm_AvramDividend_Classical_avram_wave4_p1_integrable_mark_energy_tail_iInf_zero

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave5_03b_actual_ruin_stopped_full_negative_source_taylor_L1_band_tail
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hnonneg : ∀ z : ℝ, 0 ≤ w z) (hmono : Monotone w)
    (hu : 0 < u) (hδ : 0 < δ) (huv : u + δ < v) (hv : v < C)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    ∀ (B : ℕ → Set ℝ)
      (hBm : ∀ n, MeasurableSet (B n))
      (hBneg : ∀ n, B n ⊆ Iio (0 : ℝ))
      (hBanti : Antitone B) (hBempty : (⋂ n, B n) = ∅),
      (⨅ n : ℕ, ∫⁻ p : ℝ≥0 × Ω,
        ∫⁻ z in B n, ENNReal.ofReal (|HS (p,z)|) ∂X.ν ∂μ) = 0 := by sorry
