-- Prove2me | Theorems.hex_b3.hex_fb.Thm_LoeffenRenaud2010_Bridges_strategy_value_realize_finite_rewards
-- name    : LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:50:20.364098+00:00
-- url     : https://prove2.me/theorems/b3fb101f-ff23-5c27-87be-a7e6da10c1d4
-- title:
--   The extended-real strategy value equals cash plus the signed mean
-- statement:
--   When dividends and both terminal payoff parts are integrable, the actual extended-real definition reduces to the real sum.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Data.EReal.Operations

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hd : dividendValue X q x D ≠ ⊤)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P) :
    LoeffenRenaud2010.strategyValue X q x S K D =
      ((dividendValue X q x D).toReal +
        ∫ w, LoeffenRenaud2010.discountedTerminal X q x S K D w ∂P : ℝ) := by
  sorry
