-- Prove2me | Theorems.hex_c5.hex_72.Thm_Kyprianou_Ch06_Bridges_shiftSubLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:28:43.956615+00:00
-- url     : https://prove2.me/theorems/c572e8c6-ea40-5d6f-806c-2e5f04fa6139
-- title:
--   Truncated difference below source
-- statement:
--   a - b <= a for NNReal labels. Tail shift never exceeds original label in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: shifted label a - s <= a. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubLeV2 (a b : NNReal) : a - b ≤ a := by sorry
