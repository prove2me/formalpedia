-- Prove2me | Theorems.hex_5a.hex_de.Thm_LoeffenRenaud2010_Bridges_avram_psi_quadratic_upper
-- name    : LoeffenRenaud2010.Bridges.avram_psi_quadratic_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:24:22.33158+00:00
-- url     : https://prove2.me/theorems/5ade00b6-1912-51d1-8bce-f01baae820c8
-- title:
--   The original spectrally negative exponent has quadratic upper growth
-- statement:
--   Bound the compensated small negative jumps by the squared transform argument, drop the nonpositive large-jump contribution, and bound the linear drift by a quadratic above one.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.avram_psi_quadratic_upper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ≥ 1, X.ψ θ ≤ C*θ^2 := by
  sorry
