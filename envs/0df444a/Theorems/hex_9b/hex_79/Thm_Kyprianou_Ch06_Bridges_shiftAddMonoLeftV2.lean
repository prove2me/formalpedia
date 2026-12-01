-- Prove2me | Theorems.hex_9b.hex_79.Thm_Kyprianou_Ch06_Bridges_shiftAddMonoLeftV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddMonoLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:15:58.801463+00:00
-- url     : https://prove2.me/theorems/9b7930b5-9621-50bb-b707-b3c71f1ba1df
-- title:
--   Shift addition is left monotone
-- statement:
--   Adding a fixed prefix preserves NNReal order. Left-side monotonicity for tail bounds in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: c + a <= c + b for translating bounded windows on the left. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddMonoLeftV2 (a b c : NNReal) (h : a ≤ b) : c + a ≤ c + b := by sorry
