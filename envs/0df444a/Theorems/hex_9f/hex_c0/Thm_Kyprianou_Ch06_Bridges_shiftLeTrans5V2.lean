-- Prove2me | Theorems.hex_9f.hex_c0.Thm_Kyprianou_Ch06_Bridges_shiftLeTrans5V2
-- name    : Kyprianou.Ch06.Bridges.shiftLeTrans5V2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:04:09.207283+00:00
-- url     : https://prove2.me/theorems/9fc00689-284d-5179-b0e9-cbe70e27a7b6
-- title:
--   Weak label order chains over five points
-- statement:
--   If a <= b, b <= c, c <= d and d <= e then a <= e for NNReal labels. Five-point chaining for nested tail windows in Theorem 6.15.
-- source:
--   Supports deeply nested windows for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeTrans5V2 (a b c d e : NNReal) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) : a ≤ e := by sorry
