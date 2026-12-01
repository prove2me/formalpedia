-- Prove2me | Theorems.hex_cf.hex_34.Thm_Kyprianou_Ch06_Bridges_shiftAddLeAddV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddLeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:22:43.406472+00:00
-- url     : https://prove2.me/theorems/cf3474d5-7c0b-5366-b3ed-bd647b9d213c
-- title:
--   Addition preserves paired order
-- statement:
--   If a <= b and c <= d then a + c <= b + d for NNReal labels. Product-window monotonicity for Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 and 6687b750: paired window sums. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddLeAddV2 (a b c d : NNReal) (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by sorry
