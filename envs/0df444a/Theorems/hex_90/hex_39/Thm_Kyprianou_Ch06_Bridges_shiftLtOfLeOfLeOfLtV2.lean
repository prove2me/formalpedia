-- Prove2me | Theorems.hex_90.hex_39.Thm_Kyprianou_Ch06_Bridges_shiftLtOfLeOfLeOfLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtOfLeOfLeOfLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:59:46.500946+00:00
-- url     : https://prove2.me/theorems/90390959-352a-58c9-9131-8e0619b73670
-- title:
--   Weak-weak-strict yields strict
-- statement:
--   If a <= b, b <= c and c < d then a < d for NNReal labels. Weak prefix with strict tail gives strict in Theorem 6.15.
-- source:
--   Supports strict tail cut for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtOfLeOfLeOfLtV2 (a b c d : NNReal) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c < d) : a < d := by sorry
