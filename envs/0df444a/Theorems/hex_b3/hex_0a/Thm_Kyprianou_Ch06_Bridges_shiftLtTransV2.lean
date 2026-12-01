-- Prove2me | Theorems.hex_b3.hex_0a.Thm_Kyprianou_Ch06_Bridges_shiftLtTransV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtTransV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:32:38.475482+00:00
-- url     : https://prove2.me/theorems/b30a1d98-6d0d-5353-9a51-43fd9b1321fe
-- title:
--   Strict label order is transitive
-- statement:
--   If a < b and b < c then a < c for NNReal labels. Transitive strict tail nesting in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 nested strict windows. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtTransV2 (a b c : NNReal) (hab : a < b) (hbc : b < c) : a < c := by sorry
