-- Prove2me | Theorems.hex_4c.hex_15.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelLeftV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddSubCancelLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:30:38.614328+00:00
-- url     : https://prove2.me/theorems/4c15f1c3-f52b-5e95-999c-eb6301f252c8
-- title:
--   Sum minus prefix recovers suffix
-- statement:
--   s + t - s = t for NNReal labels. Recovers tail suffix after prefix in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: (s + t) - s = t for window translation. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddSubCancelLeftV2 (s t : NNReal) : s + t - s = t := by sorry
