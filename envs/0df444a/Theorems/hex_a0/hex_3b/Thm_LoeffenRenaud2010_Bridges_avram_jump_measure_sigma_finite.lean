-- Prove2me | Theorems.hex_a0.hex_3b.Thm_LoeffenRenaud2010_Bridges_avram_jump_measure_sigma_finite
-- name    : LoeffenRenaud2010.Bridges.avram_jump_measure_sigma_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:23:51.556188+00:00
-- url     : https://prove2.me/theorems/a03b5667-ced9-5a2e-8586-4b60fae7d2ff
-- title:
--   The actual Lévy jump measure is sigma-finite
-- statement:
--   Cover negative jump magnitudes by increasing threshold sets of the integrable Lévy weight, adding the zero-mass nonnegative half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.avram_jump_measure_sigma_finite {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) : SigmaFinite X.ν := by
  sorry
