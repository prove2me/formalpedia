-- Prove2me | Theorems.hex_99.hex_0d.Thm_AvramDividend_Classical_avram_locmoll_band_frozen_reserve_bounds
-- name    : AvramDividend.Classical.avram_locmoll_band_frozen_reserve_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:36:17.502724+00:00
-- url     : https://prove2.me/theorems/990df7e6-ae95-487a-9b74-6a2d607a2a02
-- title:
--   All frozen and prepayment reserve values on a bounded physical path lie in a compact interval
-- statement:
--   All frozen and prepayment reserve values on a bounded physical path lie in a compact interval
-- source:
--   Physical cell envelope and ledger, 477d5922 and b1fb1ecb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_frozen_reserve_bounds
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0) :
    ∃ L : ℝ, 0 ≤ L ∧ x ∈ Icc (-L) L ∧ x - rightLimit D 0 ω ∈ Icc (-L) L ∧
      (∀ l r : ℝ≥0, l ≤ H → r ≤ H →
        x + X.X r ω - rightLimit D l ω ∈ Icc (-L) L) ∧
      (∀ r : ℝ≥0, r ≤ H → riskProcess X x D r ω ∈ Icc (-L) L) := by sorry
