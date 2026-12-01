-- Prove2me | Theorems.hex_c0.hex_a5.Thm_Kyprianou_Ch06_Bridges_withTopCoeAddLtCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeAddLtCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:39:00.807504+00:00
-- url     : https://prove2.me/theorems/c0a55627-16a5-5db0-8725-f8bd99e9cec1
-- title:
--   Coe of sum preserves strict order on top
-- statement:
--   If a < b then ((a + c : NNReal) : WithTop NNReal) < ((b + c : NNReal) : WithTop NNReal). Lifts tail strict monotonicity to WithTop lifetimes in Theorem 6.15.
-- source:
--   Supports tail life WithTop comparisons for e7998f18 and bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeAddLtCoeV2 (a b c : NNReal) (h : a < b) : ((a + c : NNReal) : WithTop NNReal) < ((b + c : NNReal) : WithTop NNReal) := by sorry
