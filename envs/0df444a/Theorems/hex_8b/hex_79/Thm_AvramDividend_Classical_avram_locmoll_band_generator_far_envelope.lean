-- Prove2me | Theorems.hex_8b.hex_79.Thm_AvramDividend_Classical_avram_locmoll_band_generator_far_envelope
-- name    : AvramDividend.Classical.avram_locmoll_band_generator_far_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:26:44.431044+00:00
-- url     : https://prove2.me/theorems/8b79efab-2b6e-4ad6-89ca-6ba1c140de41
-- title:
--   Uniform far-negative-mark generator envelope for a globally C2 killed test function
-- statement:
--   Uniform far-negative-mark generator envelope for a globally C2 killed test function
-- source:
--   Stopped generator drift integrability 41132654-5f33-4f87-a79c-512cc5954a72

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_generator_far_envelope
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u)
    (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc l u, ∀ y < 0, y ≤ -r →
      ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ K * min 1 (y ^ 2) := by sorry
