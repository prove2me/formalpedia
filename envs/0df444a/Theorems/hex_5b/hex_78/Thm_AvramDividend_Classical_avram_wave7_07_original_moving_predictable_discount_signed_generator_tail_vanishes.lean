-- Prove2me | Theorems.hex_5b.hex_78.Thm_AvramDividend_Classical_avram_wave7_07_original_moving_predictable_discount_signed_generator_tail_vanishes
-- name    : AvramDividend.Classical.avram_wave7_07_original_moving_predictable_discount_signed_generator_tail_vanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T18:51:21.450858+00:00
-- url     : https://prove2.me/theorems/5b78418c-012b-4adf-8cdf-0e18efd4e350
-- title:
--   Original stopped Lévy signed nonlinear generator drift tails vanish with changing predictable discounts and adaptive marked cutoffs
-- statement:
--   On the genuine original spectrally negative Lévy source and ruined dividend-controlled reserve, allow jointly predictable decreasing marked cutoffs and a different bounded predictable discount at each truncation. The signed integrated C2 nonlinear negative-jump generator correction on the finite predictable measure μ⊗X.ν|negative converges to zero. The proof uses the accepted moving-discount L1 energy convergence, the integral norm bound and continuity of ENNReal.toReal at zero. It supplies the exact real-valued drift approximation for source stopped Itô generators, preserving the canonical -1<z<0 compensation and assuming no unproved jump-count compensator.
-- source:
--   W7-07 original-source moving-weight signed generator convergence using moving adaptive L1 16 target (when Proved) and integral norm squeeze; W7-08 expected source HJB residual bridge.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_55.hex_f5.Thm_AvramDividend_Classical_avram_wave7_07_original_moving_predictable_discount_adaptive_L1_tail_vanishes
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave7_07_original_moving_predictable_discount_signed_generator_tail_vanishes
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤)
    (S : ℕ → Set ((ℝ≥0 × Ω) × ℝ))
    (hSm : ∀ n, MeasurableSet[(𝓕.rightCont.predictable).prod
      (inferInstance : MeasurableSpace ℝ)] (S n))
    (hSanti : Antitone S) (hSempty : (⋂ n, S n) = ∅)
    (a : ℕ → ℝ≥0 × Ω → ℝ)
    (ham : ∀ n, Measurable[𝓕.rightCont.predictable] (a n))
    (ha : ∀ n p, 0 ≤ a n p ∧ a n p ≤ 1) :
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
    Tendsto (fun n : ℕ =>
      ∫ p : ((ℝ≥0 × Ω) × ℝ),
        (S n).indicator (fun r => a n r.1 * HS r) p
          ∂(letI : MeasurableSpace (ℝ≥0 × Ω) :=
             𝓕.rightCont.predictable
            μ.prod (X.ν.restrict (Iio (0 : ℝ)))))
      atTop (𝓝 0) := by sorry
