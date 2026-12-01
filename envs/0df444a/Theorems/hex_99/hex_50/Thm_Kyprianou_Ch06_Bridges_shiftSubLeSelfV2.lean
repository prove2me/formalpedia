-- Prove2me | Theorems.hex_99.hex_50.Thm_Kyprianou_Ch06_Bridges_shiftSubLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:53:33.161159+00:00
-- url     : https://prove2.me/theorems/9950e5bc-6e39-5dc6-bba8-937e6351bbd5
-- title:
--   Truncated subtraction is bounded by self
-- statement:
--   For NNReal labels a s, a - s <= a. Tail labels are bounded in Theorem 6.15.
-- source:
--   Supports tail label bounds for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubLeSelfV2 (a s : NNReal) : a - s ≤ a := by sorry
