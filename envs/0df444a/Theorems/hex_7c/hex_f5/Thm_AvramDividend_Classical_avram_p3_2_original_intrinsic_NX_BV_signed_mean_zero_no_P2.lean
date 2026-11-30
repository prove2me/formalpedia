-- Prove2me | Theorems.hex_7c.hex_f5.Thm_AvramDividend_Classical_avram_p3_2_original_intrinsic_NX_BV_signed_mean_zero_no_P2
-- name    : AvramDividend.Classical.avram_p3_2_original_intrinsic_NX_BV_signed_mean_zero_no_P2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T12:10:09.629765+00:00
-- url     : https://prove2.me/theorems/7cf52fcc-432f-497f-b046-b889341a5080
-- title:
--   Original BV stopped signed jump compensation with intrinsic NX and no assumed P2 rate
-- statement:
--   For the original bounded-variation spectrally negative Lévy X and its intrinsic jump count NX, the original dividend D yields integrable mean-zero stopped nonlinear signed compensation. The full Borel marked P2 rate and probability instance are deduced from already-proved original X theorems; all genuine stopped-clock, compact-band, regularity, measurability and Lévy integrability conditions remain.
-- source:
--   Proved original intrinsic full Borel rate 6e7ca9f2; Proved fully constructed stopped BV signed compensation 1e2ddfab. No Open parents.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_6e.hex_7c.Thm_AvramDividend_Classical_avram_p3_c_bvchain_original_intrinsic_NX_P2_rate
import Theorems.hex_1e.hex_2d.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_P2_intrinsic_fully_constructed_stopped_signed_mean_zero

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem AvramDividend.Classical.avram_p3_2_original_intrinsic_NX_BV_signed_mean_zero_no_P2{Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
     {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (NX : Ω → Measure (ℝ≥0 × ℝ))
    (hNX : ∀ ω, NX ω = ((Measure.count.restrict
      {u : ℝ≥0 | 0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))))
        (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτBound : ∀ ω, τ ω ≤ T)
    (hτ : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0) (q : ℝ) (hq : 0 ≤ q)
    (a b L R : ℝ) (ha : 0 < a) (ha2 : a ≤ 2) (hab : a ≤ b)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLip : ∀ u ∈ Icc (a / 2) b, ∀ v ∈ Icc (a / 2) b,
      |w u - w v| ≤ L * |u - v|)
    (hWbound : ∀ v : ℝ, v ≤ b → |w v| ≤ R)
    (E : Set (ℝ≥0 × Ω))
    (hEm : MeasurableSet[𝓕.rightCont.predictable] E)
    (hEregion : ∀ p ∈ E, Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc a b)
    (hν : (∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂X.ν) < ⊤)
    (G : ((ℝ≥0 × Ω) × ℝ) → ℝ)
    (hG : ∀ p, G p = if p.1 ∈ E ∧ p.2 < 0 then
      Real.exp (-(q * (p.1.1 : ℝ))) *
      (w (Function.leftLim (fun s : ℝ≥0 => x + X.X s p.1.2 -
        rightLimit D s p.1.2) p.1.1 + p.2) -
       w (Function.leftLim (fun s : ℝ≥0 => x + X.X s p.1.2 -
        rightLimit D s p.1.2) p.1.1)) else 0)
    (H : ((ℝ≥0 × Ω) × ℝ) → ℝ)
    (hH : H = fun p =>
      if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0) :
    Integrable (fun ω =>
      (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
      (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map
          Real.toNNReal))) P ∧
    (∫ ω, ((∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
      (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map
          Real.toNNReal))) ∂P) = 0 := by sorry
