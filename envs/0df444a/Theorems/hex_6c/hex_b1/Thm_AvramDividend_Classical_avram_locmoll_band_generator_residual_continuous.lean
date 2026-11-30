-- Prove2me | Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
-- name    : AvramDividend.Classical.avram_locmoll_band_generator_residual_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:26:46.645412+00:00
-- url     : https://prove2.me/theorems/6cb1448a-83e6-4ff4-a93a-e2db4faf1af8
-- title:
--   Generator residual continuous on a compact positive band for any C2 killed function
-- statement:
--   Generator residual continuous on a compact positive band for any C2 killed function
-- source:
--   Stopped generator drift integrability 41132654-5f33-4f87-a79c-512cc5954a72

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_generator_residual_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u)
    (q : ℝ) :
    ContinuousOn (fun x : ℝ => X.generator g x - q * g x) (Icc l u) := by sorry
