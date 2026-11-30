-- Prove2me | Theorems.hex_82.hex_db.Thm_AvramDividend_Classical_avram_wave5_03b_actual_full_negative_C2_source_generator_drift_uniform_ENorm_bound
-- name    : AvramDividend.Classical.avram_wave5_03b_actual_full_negative_C2_source_generator_drift_uniform_ENorm_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T11:21:06.164348+00:00
-- url     : https://prove2.me/theorems/82dbf95f-e809-441f-8ba8-11d878116ac7
-- title:
--   Pathwise uniform boundedness of actual stopped nonlinear Lévy generator negative jump drift
-- statement:
--   For the original spectrally negative Lévy X, adapted dividend control D and localised general interior-C² w, there exists one deterministic finite ENNReal constant K bounding the absolute norm of the entire negative-mark signed source generator drift at every prepayment reserve time and sample, after the inclusive ruin stop. This uses original X.nu min(1,z²) Lévy integrability and the uniform original C² nonlinear Taylor envelope, plus the exact source generator drift equality. It is stronger than finite-horizon first moment, and does not assume source compensated martingales.
-- source:
--   Canonical Proved 5eef1de0 full negative original X source quadratic Taylor envelope, canonical Proved 5e3be45e exact stopped generator drift equality, pinned X.ν_integrable, Mathlib lintegral_ofReal_ne_top_iff_integrable, ENorm integral inequality, ENNReal.ofReal_le_ofReal.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_5e.hex_ef.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_source_taylor_L1_envelope
import Theorems.hex_5e.hex_3b.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_source_generator_jump_drift_integral_eq

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave5_03b_actual_full_negative_C2_source_generator_drift_uniform_ENorm_bound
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
    (huv : u + δ < v) (hv : v < C) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ p : ℝ≥0 × Ω,
        ‖∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν‖ₑ ≤ K := by sorry
