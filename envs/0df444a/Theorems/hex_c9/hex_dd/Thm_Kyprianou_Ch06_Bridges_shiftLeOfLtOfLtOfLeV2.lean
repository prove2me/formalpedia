-- Prove2me | Theorems.hex_c9.hex_dd.Thm_Kyprianou_Ch06_Bridges_shiftLeOfLtOfLtOfLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeOfLtOfLtOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:04:09.362166+00:00
-- url     : https://prove2.me/theorems/c9ddee23-1884-5af6-b66c-273cfafd1a25
-- title:
--   Strict-strict-weak yields weak
-- statement:
--   If a < b, b < c and c <= d then a <= d for NNReal labels. Double-strict head with weak tail in Theorem 6.15.
-- source:
--   Supports mixed chaining for e7998f18 strict cut. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeOfLtOfLtOfLeV2 (a b c d : NNReal) (hab : a < b) (hbc : b < c) (hcd : c ≤ d) : a ≤ d := by sorry
