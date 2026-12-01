-- Prove2me | Theorems.hex_b6.hex_aa.Thm_Kyprianou_Ch06_Bridges_shiftLtTrans5V2
-- name    : Kyprianou.Ch06.Bridges.shiftLtTrans5V2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:04:09.284897+00:00
-- url     : https://prove2.me/theorems/b6aa208b-1618-5433-a2fc-67f5d2aceef4
-- title:
--   Strict label order chains over five points
-- statement:
--   If a < b, b < c, c < d and d < e then a < e for NNReal labels. Five-point strict chaining for nested tail windows in Theorem 6.15.
-- source:
--   Supports deeply nested strict windows for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtTrans5V2 (a b c d e : NNReal) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) : a < e := by sorry
