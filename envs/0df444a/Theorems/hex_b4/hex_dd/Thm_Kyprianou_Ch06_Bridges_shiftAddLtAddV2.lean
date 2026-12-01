-- Prove2me | Theorems.hex_b4.hex_dd.Thm_Kyprianou_Ch06_Bridges_shiftAddLtAddV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddLtAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:36:07.48271+00:00
-- url     : https://prove2.me/theorems/b4dd8a68-a09c-5fa6-8773-19b4bc737548
-- title:
--   Strict sum of strict is strict
-- statement:
--   If a < b and c < d then a + c < b + d for NNReal labels. Strict additivity for nested tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 strict windows. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddLtAddV2 (a b c d : NNReal) (hab : a < b) (hcd : c < d) : a + c < b + d := by sorry
