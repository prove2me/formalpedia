-- Prove2me | Theorems.hex_d7.hex_83.Thm_Kyprianou_Ch06_Bridges_shiftLeTrans4V2
-- name    : Kyprianou.Ch06.Bridges.shiftLeTrans4V2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:57:41.645747+00:00
-- url     : https://prove2.me/theorems/d783a978-80a0-54bd-bff7-56c4695eb9c4
-- title:
--   Weak label order chains over four points
-- statement:
--   If a <= b, b <= c and c <= d then a <= d for NNReal labels. Four-point chaining for nested tail windows in Theorem 6.15.
-- source:
--   Supports nested window chaining for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeTrans4V2 (a b c d : NNReal) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : a ≤ d := by sorry
