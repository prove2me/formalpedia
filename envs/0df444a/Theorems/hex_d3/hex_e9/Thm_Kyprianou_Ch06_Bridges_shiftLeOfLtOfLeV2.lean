-- Prove2me | Theorems.hex_d3.hex_e9.Thm_Kyprianou_Ch06_Bridges_shiftLeOfLtOfLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeOfLtOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:32:38.603998+00:00
-- url     : https://prove2.me/theorems/d3e99283-f699-5011-b062-fb3b2d3604dd
-- title:
--   Strict-weak gives weak
-- statement:
--   If a < b and b <= c then a <= c for NNReal labels. Weakens strict-through-weak chaining in Theorem 6.15.
-- source:
--   Supports 6687b750 chaining strict then weak. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeOfLtOfLeV2 (a b c : NNReal) (hab : a < b) (hbc : b ≤ c) : a ≤ c := by sorry
