-- Prove2me | Theorems.hex_cf.hex_66.Thm_Kyprianou_Ch06_Bridges_shiftMulNonnegV2
-- name    : Kyprianou.Ch06.Bridges.shiftMulNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:47:15.703817+00:00
-- url     : https://prove2.me/theorems/cf66a4ee-2d35-5b8e-8d19-98960e538b85
-- title:
--   Product of labels is nonnegative
-- statement:
--   For NNReal labels a b, 0 <= a * b. Nonnegativity for rate products in Theorem 6.15.
-- source:
--   Supports rate product bounds for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftMulNonnegV2 (a b : NNReal) : 0 ≤ a * b := by sorry
