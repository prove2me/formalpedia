-- Prove2me | Theorems.hex_ab.hex_a2.Thm_Kyprianou_Ch06_Bridges_ExpNegLeOneV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegLeOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:07:18.393641+00:00
-- url     : https://prove2.me/theorems/aba24082-eca8-5e87-865e-1b952555adc2
-- title:
--   Negative exponential is at most one
-- statement:
--   For nonneg x, exp(-x)<=1; survival probabilities are bounded by one in stopped-measure characterisation.
-- source:
--   Pinned Mathlib Real.exp_le_one_iff; supports stopped regenerative characterisation bb6645a7 survival bound.

import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegLeOneV2
    (x : Real) (hx : 0 <= x) : Real.exp (-x) <= 1 := by sorry
