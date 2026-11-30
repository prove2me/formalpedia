-- Prove2me | Theorems.hex_8f.hex_ec.Thm_AvramDividend_Classical_avram_wave5_03b_actual_separated_band_absolute_taylor_intrinsic_eq_finite_source_sum
-- name    : AvramDividend.Classical.avram_wave5_03b_actual_separated_band_absolute_taylor_intrinsic_eq_finite_source_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T14:55:29.979259+00:00
-- url     : https://prove2.me/theorems/8feca54c-9dfc-4212-8f2d-a4f87ab660ef
-- title:
--   Actual original stopped nonlinear C² Taylor marked integral on a separated negative band equals a finite sum of genuine source jumps
-- statement:
--   For every original Lévy X and adapted D, the inclusive ruin-stopped prepayment C² Taylor absolute jump reward integrated against the intrinsic original marked source measure over a measurable negative band separated from zero is exactly the finite sum of the same original source jumps in (s,t]. Construct the finite source jump set pathwise for BV and UBV, so there is no assumed enumeration or independent Poisson substitute.
-- source:
--   Canonical Proved actual separated original finite band automatic Finset 42443bab, original intrinsic marked source nonnegative integral equals literal source jump sum e4542c93, actual rightCont stopped prepayment C² kernel joint predictability 0e0663b1, pinned Mathlib tsum_eq_sum. All input sources literal X and D.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_42.hex_44.Thm_AvramDividend_Classical_avram_wave5_03b_actual_separated_source_band_stopped_ito_balance
import Theorems.hex_e4.hex_54.Thm_AvramDividend_Classical_avram_wave4_04a_actual_intrinsic_lintegral_eq_jump_sum
import Theorems.hex_0e.hex_06.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem AvramDividend.Classical.avram_wave5_03b_actual_separated_band_absolute_taylor_intrinsic_eq_finite_source_sum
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
    (s t : ℝ≥0) (ω : Ω)
    (B : Set ℝ) (hBm : MeasurableSet B)
    (hBneg : B ⊆ Iio (0 : ℝ))
    (ε : ℝ) (hε : 0 < ε)
    (hBsep : ∀ z ∈ B, ε ≤ dist z 0) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun r : ℝ≥0 => x + X.X r p.2 - rightLimit D r p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    let J : ℝ≥0 → Ω → ℝ := fun r η =>
      X.X r η - Function.leftLim (fun z : ℝ≥0 => X.X z η) r
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun η =>
      ((Measure.count.restrict {r : ℝ≥0 | 0 < r ∧ J r η ≠ 0}).map
        (fun r : ℝ≥0 => (r, J r η)))
    ∃ T : Finset ℝ≥0,
      (∀ r : ℝ≥0, r ∈ T ↔ s < r ∧ r ≤ t ∧ J r ω ∈ B) ∧
      (∫⁻ p : ℝ≥0 × ℝ,
        (if s < p.1 ∧ p.1 ≤ t ∧ p.2 ∈ B then
          ENNReal.ofReal (|HS ((p.1,ω),p.2)|) else 0) ∂NX ω) =
      ∑ r ∈ T, ENNReal.ofReal (|HS ((r,ω),J r ω)|) := by sorry
