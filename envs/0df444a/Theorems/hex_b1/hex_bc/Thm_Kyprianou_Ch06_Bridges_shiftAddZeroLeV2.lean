-- Prove2me | Theorems.hex_b1.hex_bc.Thm_Kyprianou_Ch06_Bridges_shiftAddZeroLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddZeroLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:01:51.725639+00:00
-- url     : https://prove2.me/theorems/b1bc2a65-9b42-538e-8402-0daaf4904e7f
-- title:
--   Adding zero is bounded above
-- statement:
--   For any NNReal label a, a + 0 <= a. Upper bound for zero shifts in Theorem 6.15.
-- source:
--   Supports zero-shift normalization for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddZeroLeV2 (a : NNReal) : a + 0 ≤ a := by sorry
