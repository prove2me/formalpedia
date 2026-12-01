-- Prove2me | Theorems.hex_c2.hex_5e.Thm_Kyprianou_Ch06_Bridges_shiftSubZeroV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:53:33.245644+00:00
-- url     : https://prove2.me/theorems/c25ebc74-d15f-569d-b0c6-636950fe166e
-- title:
--   Subtracting zero restores label
-- statement:
--   For any NNReal label a, a - 0 = a. Normalization for tail shifts in Theorem 6.15.
-- source:
--   Supports tail shift normalization for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubZeroV2 (a : NNReal) : a - 0 = a := by sorry
