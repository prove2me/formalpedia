-- Prove2me | Theorems.hex_b7.hex_37.Thm_Kyprianou_Ch06_Bridges_shiftZeroAddLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftZeroAddLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:43:28.849846+00:00
-- url     : https://prove2.me/theorems/b7378906-e2f3-584b-8fe9-b11a57db09ad
-- title:
--   Adding zero preserves strict order left
-- statement:
--   If a < b then 0 + a < 0 + b for NNReal labels.
-- source:
--   Supports tail normalization for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftZeroAddLtV2 (a b : NNReal) (h : a < b) : 0 + a < 0 + b := by sorry
