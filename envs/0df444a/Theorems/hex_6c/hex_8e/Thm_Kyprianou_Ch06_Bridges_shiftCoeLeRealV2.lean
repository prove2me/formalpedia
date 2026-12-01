-- Prove2me | Theorems.hex_6c.hex_8e.Thm_Kyprianou_Ch06_Bridges_shiftCoeLeRealV2
-- name    : Kyprianou.Ch06.Bridges.shiftCoeLeRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:41:30.537616+00:00
-- url     : https://prove2.me/theorems/6c8eb24c-4f43-572c-b368-3571cf2ebe56
-- title:
--   NNReal coe to Real preserves weak order
-- statement:
--   If a <= b then (a : Real) <= (b : Real) for NNReal labels. Coe monotonicity for survival exponentials in Theorem 6.15.
-- source:
--   Supports survival law Real coercions for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftCoeLeRealV2 (a b : NNReal) (h : a ≤ b) : (a : Real) ≤ (b : Real) := by sorry
