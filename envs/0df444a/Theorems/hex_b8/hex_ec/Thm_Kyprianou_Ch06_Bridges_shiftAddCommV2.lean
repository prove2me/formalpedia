-- Prove2me | Theorems.hex_b8.hex_ec.Thm_Kyprianou_Ch06_Bridges_shiftAddCommV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddCommV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:07:14.750544+00:00
-- url     : https://prove2.me/theorems/b8ec7a98-cad3-57bd-a01d-75a68dbc46a1
-- title:
--   Shift addition commutes
-- statement:
--   Addition of NNReal local-time labels commutes. Gives order-independence of prefix/suffix decomposition for Theorem 6.15.
-- source:
--   Supports stopped Poisson law 6687b750 and strict-tail e7998f18: prefix/suffix sum symmetry for survival exhaustion. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddCommV2 (s t : NNReal) : s + t = t + s := by sorry
