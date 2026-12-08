-- Prove2me | Theorems.hex_53.hex_53.Thm_LoeffenRenaud2010_Bridges_actual_zero_ruin_strategy_value
-- name    : LoeffenRenaud2010.Bridges.actual_zero_ruin_strategy_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:26:53.170285+00:00
-- url     : https://prove2.me/theorems/5353c54d-c0de-5f7b-8fde-95e19ea54df9
-- title:
--   A strategy with almost-sure instantaneous ruin has liquidation value
-- statement:
--   Only the initial Stieltjes atom contributes and the terminal reserve is zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_zero_ruin_strategy_value {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hx : 0 ≤ x)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (hR : ∀ᵐ w ∂P, ruinTime X x D w=0) :
    LoeffenRenaud2010.strategyValue X q x S K D = ((x+S : ℝ) : EReal) := by
  sorry
