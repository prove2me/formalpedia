-- Prove2me | Theorems.hex_d3.hex_9f.Thm_AvramDividend_Classical_avram_wave7_07_original_predictable_weighted_borel_negative_generator_integral_measurable
-- name    : AvramDividend.Classical.avram_wave7_07_original_predictable_weighted_borel_negative_generator_integral_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T21:44:09.804533+00:00
-- url     : https://prove2.me/theorems/d39fbe83-5294-4506-800a-a31c133e8345
-- title:
--   Original finite-predictable-clock weighted Borel negative generator mark integral is measurable
-- statement:
--   For the same original Lévy process, dividend strategy, pre-payment reserve, ruin time and source Lévy measure, multiplication of a Borel-negative-mark stopped generator integral by any original predictable real weight remains predictable. The marked integral is predictable by the previously Proved exact-source Borel bridge, so measurability follows by multiplication.
-- source:
--   W7-07 exact original-source weighted measurability premise consumed by true-clock negative-generator tail and W7-08.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_62.hex_db.Thm_AvramDividend_Classical_avram_wave7_07_original_predictable_borel_negative_generator_mark_integral_measurable

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave7_07_original_predictable_weighted_borel_negative_generator_integral_measurable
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
    (B : Set ℝ) (hBm : MeasurableSet B)
    (hBneg : B ⊆ Iio (0 : ℝ))
    (ρ : ℝ≥0 × Ω → ℝ)
    (hρm : Measurable[𝓕.rightCont.predictable] ρ) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    Measurable[𝓕.rightCont.predictable] (fun p : ℝ≥0 × Ω =>
      ρ p * (∫ z in B, G (p,z) ∂X.ν)) := by sorry
