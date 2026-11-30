-- Prove2me | Theorems.hex_61.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_quadratic_jump_integrable
-- name    : AvramDividend.Classical.avram_locmoll_quadratic_jump_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:34:09.828326+00:00
-- url     : https://prove2.me/theorems/61a7b4f6-5f37-4ab9-af0c-3ac92cfdfd62
-- title:
--   Integrability of positively tilted quadratic exponential negative jump weights
-- statement:
--   Integrability of positively tilted quadratic exponential negative jump weights
-- source:
--   Avram dividend local verification quadratic weighted exponential generator proof

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_quadratic_jump_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun y : ℝ => Real.exp (ρ*y)*(Real.exp y-1)^2) (Iio 0) X.ν := by sorry
