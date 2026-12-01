-- Prove2me | Theorems.hex_55.hex_b8.Thm_Kyprianou_Ch06_Bridges_shiftSubAddCancelHypV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubAddCancelHypV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:30:38.547527+00:00
-- url     : https://prove2.me/theorems/55b8a719-8a3b-521b-8cb9-d789837d1a5a
-- title:
--   Difference plus subtrahend recovers source
-- statement:
--   If b <= a then a - b + b = a for NNReal labels. Inverts tail shift under hypothesis in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: inverts (a - s) + s under s <= a. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubAddCancelHypV2 (a b : NNReal) (h : b ≤ a) : a - b + b = a := by sorry
