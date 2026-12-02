-- Prove2me | Theorems.hex_d9.hex_17.Thm_Kyprianou_Ch06_Bridges_expNegMulLtOneV2
-- name    : Kyprianou.Ch06.Bridges.expNegMulLtOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:21:59.164085+00:00
-- url     : https://prove2.me/theorems/d9176638-6687-5d90-b8d1-e1b327e333b8
-- title:
--   Negative exponential product is below one for positive rate and time
-- statement:
--   For positive rate q and positive time s, exp(-q*s)<1. Gives strict killing probability for positive infinite-excursion rate in Theorem 6.15 stopped law.
-- source:
--   Kyprianou (2006), Theorem 6.15, equations 6.11-6.14 via Post 0398e7da: survival P(s<life)=exp(-q s); q>0 implies nontrivial killing.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expNegMulLtOneV2 (q s : Real) (hq : 0 < q) (hs : 0 < s) : Real.exp (-q * s) < 1 := by sorry
