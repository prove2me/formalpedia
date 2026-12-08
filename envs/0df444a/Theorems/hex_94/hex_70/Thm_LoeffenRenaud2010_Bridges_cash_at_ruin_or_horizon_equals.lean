-- Prove2me | Theorems.hex_94.hex_70.Thm_LoeffenRenaud2010_Bridges_cash_at_ruin_or_horizon_equals
-- name    : LoeffenRenaud2010.Bridges.cash_at_ruin_or_horizon_equals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:24:01.035424+00:00
-- url     : https://prove2.me/theorems/947062ce-6ca1-52c3-ba64-e1885a7e6ae6
-- title:
--   Stopping at ruin or a strictly positive horizon is the exact strict horizon cash window
-- statement:
--   The minimum clock retains the special zero atom and excludes a positive ruin endpoint.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.cash_at_ruin_or_horizon_equals (τ : ℝ≥0∞) (T : ℝ≥0) (hT : 0 < T) :
    let s := (min τ (T:ℝ≥0∞)).toNNReal
    paymentTimes τ ∩ {t | t < (s:ℝ) ∨ t=0} =
      paymentTimes τ ∩ Iio (T:ℝ) := by
  sorry
