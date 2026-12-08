-- Prove2me | Theorems.hex_ad.hex_8b.Thm_LoeffenRenaud2010_Bridges_actual_terminal_nonpositive
-- name    : LoeffenRenaud2010.Bridges.actual_terminal_nonpositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:54:44.612177+00:00
-- url     : https://prove2.me/theorems/ad8b8e94-3e56-5fd7-8f4f-6ba7ac3961a4
-- title:
--   The actual post-payment surplus is nonpositive at finite ruin
-- statement:
--   Use right continuity at the first instant of negative reserve and preserve the time-zero convention.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_terminal_nonpositive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : Ω) (hR : ruinTime X x D w ≠ ⊤) :
    LoeffenRenaud2010.terminalSurplus X x D w ≤ 0 := by
  sorry
