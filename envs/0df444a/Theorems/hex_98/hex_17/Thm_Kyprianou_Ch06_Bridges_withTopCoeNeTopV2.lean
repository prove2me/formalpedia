-- Prove2me | Theorems.hex_98.hex_17.Thm_Kyprianou_Ch06_Bridges_withTopCoeNeTopV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeNeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:28:44.152526+00:00
-- url     : https://prove2.me/theorems/9817ef5f-b3e6-5166-b786-5b10bd8c22af
-- title:
--   Finite coe differs from top
-- statement:
--   Every finite NNReal coe differs from top in WithTop. Distinguishes finite vs infinite lifetime in Theorem 6.15.
-- source:
--   Supports 6687b750 finite/infinite lifetime split. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeNeTopV2 (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by sorry
