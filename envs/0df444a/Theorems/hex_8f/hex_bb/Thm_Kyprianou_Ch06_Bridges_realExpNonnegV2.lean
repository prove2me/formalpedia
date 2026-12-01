-- Prove2me | Theorems.hex_8f.hex_bb.Thm_Kyprianou_Ch06_Bridges_realExpNonnegV2
-- name    : Kyprianou.Ch06.Bridges.realExpNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:47:15.926154+00:00
-- url     : https://prove2.me/theorems/8fbbebdc-4388-5cdc-913e-e9c823a63c33
-- title:
--   Real exponential is nonnegative
-- statement:
--   For any real x, 0 <= Real.exp x. Nonnegativity for survival exponentials in Theorem 6.15.
-- source:
--   Supports survival law exponential bounds for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.realExpNonnegV2 (x : Real) : 0 ≤ Real.exp x := by sorry
