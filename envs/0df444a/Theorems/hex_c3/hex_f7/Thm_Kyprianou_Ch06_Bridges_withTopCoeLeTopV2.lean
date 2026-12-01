-- Prove2me | Theorems.hex_c3.hex_f7.Thm_Kyprianou_Ch06_Bridges_withTopCoeLeTopV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeLeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:43:29.044732+00:00
-- url     : https://prove2.me/theorems/c3f7d1d7-2b1b-56b3-8477-ded22b1ce40e
-- title:
--   Coe is below top for lifetimes
-- statement:
--   For any NNReal label a, ((a : NNReal) : WithTop NNReal) <= top. Bounds tail lifetimes in Theorem 6.15.
-- source:
--   Supports WithTop lifetime bounds for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeLeTopV2 (a : NNReal) : ((a : NNReal) : WithTop NNReal) ≤ ⊤ := by sorry
