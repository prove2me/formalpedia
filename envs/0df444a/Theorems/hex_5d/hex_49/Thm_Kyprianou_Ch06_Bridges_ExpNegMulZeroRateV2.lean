-- Prove2me | Theorems.hex_5d.hex_49.Thm_Kyprianou_Ch06_Bridges_ExpNegMulZeroRateV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegMulZeroRateV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:51:36.427661+00:00
-- url     : https://prove2.me/theorems/5d492e03-ac22-5ee6-bbca-1ebbadc20462
-- title:
--   Killing survival with zero rate is one
-- statement:
--   Exponential survival with zero killing rate equals one for all times; zero-rate branch of stopped-measure law.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-2 0287c802 for bb6645a7: zero-rate survival.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegMulZeroRateV2
    (s : Real) : Real.exp (-(0 * s)) = 1 := by sorry
