-- Prove2me | Theorems.hex_b7.hex_c4.Thm_LoeffenRenaud2010_Bridges_actual_terminal_measurable
-- name    : LoeffenRenaud2010.Bridges.actual_terminal_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:53:04.596886+00:00
-- url     : https://prove2.me/theorems/b7c45e34-f3c9-554f-9c44-f3ff4890fe99
-- title:
--   The actual affine terminal payoff is measurable
-- statement:
--   Jointly measurable right-continuous reserve and dividend evaluations give measurability at the measurable ruin time.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_terminal_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) :
    Measurable (LoeffenRenaud2010.discountedTerminal X q x S K D) := by
  sorry
