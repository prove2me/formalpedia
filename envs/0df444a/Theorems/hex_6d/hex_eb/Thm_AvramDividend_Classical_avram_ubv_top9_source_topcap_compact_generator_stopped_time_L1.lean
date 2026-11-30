-- Prove2me | Theorems.hex_6d.hex_eb.Thm_AvramDividend_Classical_avram_ubv_top9_source_topcap_compact_generator_stopped_time_L1
-- name    : AvramDividend.Classical.avram_ubv_top9_source_topcap_compact_generator_stopped_time_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-07T18:55:33.20005+00:00
-- url     : https://prove2.me/theorems/6deb3f74-0558-48f7-a03b-cfe21b908146
-- title:
--   Original infinite-cap compact HJB generator is integrable at arbitrary source stopping clocks
-- statement:
--   For the same original spectrally negative Levy process, right-payment reserve, ruin indicator and positive compact surplus strip, the source generator-minus-discount drift is integrable after physical time integration up to any right-continuous filtration stopping clock. The actual source measure on the predictable sigma algebra is transferred by a Proved original stopped-clock Fubini theorem; it uses the exact probability law and true finite physical horizon and requires no finite spatial surplus cap.
-- source:
--   ca1e7b57 (Proved topcap predictable Gaussian and HJB L1); e7333410 (Proved original predictable inclusive stopping time Fubini transfer). Feeds conditional source jump-HJB expected-sign step and physical witness 25573e81. Exact σ belongs to 𝓕.rightCont.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ubv_top9_source_topcap_compact_generator_stopped_time_L1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (C : ℝ≥0∞)
    (hD : IsAdmissibleLe X x C D) (hTop : C = ⊤)
    (w : ℝ → ℝ)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (q : ℝ)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (u v δ a b B : ℝ) (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < B)
    (ha : 0 < a) (hau : a < u + δ) (hvb : v < b) (hb : b < B)
    (T : ℝ≥0) (σ : Ω → ℝ≥0)
    (hσstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (σ ω : WithTop ℝ≥0))) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let ρ : ℝ≥0 × Ω → ℝ := fun p =>
      if (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 then 1 else 0
    let R : ℝ≥0 × Ω → ℝ := fun p =>
      ρ p * (if Y p ∈ Icc (u + δ) v then
        X.generator w (Y p) - q * w (Y p) else 0)
    Integrable (fun ω : Ω => ∫ t : ℝ≥0,
      if t ≤ σ ω then R (t, ω) else 0
      ∂(((volume : Measure ℝ).restrict
        (Icc 0 (T : ℝ))).map Real.toNNReal)) P := by sorry
