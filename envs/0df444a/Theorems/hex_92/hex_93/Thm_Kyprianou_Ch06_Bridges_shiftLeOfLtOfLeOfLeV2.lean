-- Prove2me | Theorems.hex_92.hex_93.Thm_Kyprianou_Ch06_Bridges_shiftLeOfLtOfLeOfLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeOfLtOfLeOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:59:46.311285+00:00
-- url     : https://prove2.me/theorems/9293d41e-0fca-541e-a3e9-d4f1e5eadb78
-- title:
--   Strict-weak-weak yields weak
-- statement:
--   If a < b, b <= c and c <= d then a <= d for NNReal labels. Strict head with weak tail gives weak in Theorem 6.15.
-- source:
--   Supports weak chaining with strict head for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeOfLtOfLeOfLeV2 (a b c d : NNReal) (hab : a < b) (hbc : b ≤ c) (hcd : c ≤ d) : a ≤ d := by sorry
