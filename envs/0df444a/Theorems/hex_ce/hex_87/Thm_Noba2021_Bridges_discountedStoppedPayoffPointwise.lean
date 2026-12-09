-- Prove2me | Theorems.hex_ce.hex_87.Thm_Noba2021_Bridges_discountedStoppedPayoffPointwise
-- name    : Noba2021.Bridges.discountedStoppedPayoffPointwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:32:39.83916+00:00
-- url     : https://prove2.me/theorems/ce878568-12e6-5db2-b9e5-22ec93ec813f
-- title:
--   Pointwise estimate for the discounted free versus stopped payoff
-- statement:
--   The difference is bounded by the Lipschitz residual displacement and the time interval times the absolute stopped value.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedStoppedPayoffPointwise (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (q s t x a b : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-q*t)*w (x+b)-Real.exp (-q*s)*w (x+a)| ≤
      (L:ℝ)*|b-a|+q*t*|w (x+a)| := by sorry
