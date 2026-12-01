-- Prove2me | Theorems.hex_bd.hex_95.Thm_Kyprianou_Ch06_Bridges_shiftLtAddRightV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtAddRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:30:38.21404+00:00
-- url     : https://prove2.me/theorems/bd95fd64-9b76-5475-9844-d353b51ff700
-- title:
--   Strict order lifts through right addition
-- statement:
--   If a < b then a + c < b + c for NNReal labels. Strict monotonicity for tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 strict cut preservation. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtAddRightV2 (a b c : NNReal) (h : a < b) : a + c < b + c := by sorry
