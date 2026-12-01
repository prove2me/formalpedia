-- Prove2me | Theorems.hex_67.hex_d5.Thm_Kyprianou_Ch06_Bridges_shiftSubMonoLeftV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubMonoLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:57:41.513918+00:00
-- url     : https://prove2.me/theorems/67d514e7-98aa-5242-ac2b-bbfc5f4e56e9
-- title:
--   Truncated subtraction reverses order on subtrahend
-- statement:
--   If a <= b then s - b <= s - a for NNReal labels. Contravariant monotonicity for tail respect levels in Theorem 6.15.
-- source:
--   Supports tail respect-level monotonicity for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubMonoLeftV2 (a b s : NNReal) (h : a ≤ b) : s - b ≤ s - a := by sorry
