-- Prove2me | Theorems.hex_a3.hex_25.Thm_AvramDividend_Classical_avram_locmoll_band_generator_uniform_envelope
-- name    : AvramDividend.Classical.avram_locmoll_band_generator_uniform_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:26:44.932705+00:00
-- url     : https://prove2.me/theorems/a32574f5-b7ce-426e-8095-15bf845f9f46
-- title:
--   Uniform compensated generator kernel dominated by the Lévy min-square integrable weight
-- statement:
--   Uniform compensated generator kernel dominated by the Lévy min-square integrable weight
-- source:
--   Stopped generator drift integrability 41132654-5f33-4f87-a79c-512cc5954a72

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_generator_uniform_envelope
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc l u, ∀ y < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ K * min 1 (y ^ 2) := by sorry
