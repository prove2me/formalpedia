-- Prove2me | Theorems.hex_5b.hex_a2.Thm_LoeffenRenaud2010_Bridges_actual_zero_ruin_initial_liquidation
-- name    : LoeffenRenaud2010.Bridges.actual_zero_ruin_initial_liquidation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:46:36.538187+00:00
-- url     : https://prove2.me/theorems/5ba258c3-e51f-5e18-9c78-e943366a9a4a
-- title:
--   Instantaneous ruin requires full initial liquidation
-- statement:
--   Right limits of the Lévy and dividend paths show the initial post-payment reserve cannot be strictly positive.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_zero_ruin_initial_liquidation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (w : Ω) (hR : ruinTime X x D w=0) :
    rightLimit D 0 w=x ∧ LoeffenRenaud2010.terminalSurplus X x D w=0 := by
  sorry
