-- Prove2me | Theorems.hex_d7.hex_b7.Thm_Kyprianou_Ch06_Bridges_ennrealOfRealExpNeTopV2
-- name    : Kyprianou.Ch06.Bridges.ennrealOfRealExpNeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:49:37.362382+00:00
-- url     : https://prove2.me/theorems/d7b73e71-5813-5f3e-ba64-d60878019d24
-- title:
--   OfReal exp is finite
-- statement:
--   For any real x, ENNReal.ofReal (Real.exp x) != top. Finiteness for survival masses in Theorem 6.15.
-- source:
--   Supports n Einf < top finiteness for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.Bridges.ennrealOfRealExpNeTopV2 (x : Real) : ENNReal.ofReal (Real.exp x) ≠ ⊤ := by sorry
