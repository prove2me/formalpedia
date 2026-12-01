-- Prove2me | Theorems.hex_6a.hex_c8.Thm_Kyprianou_Ch06_Bridges_withTopCoeAddLeCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeAddLeCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:41:30.481947+00:00
-- url     : https://prove2.me/theorems/6ac869a9-de24-5f7c-8b14-e829837fa0e0
-- title:
--   Coe of sum preserves weak order on top
-- statement:
--   If a <= b then ((a + c : NNReal) : WithTop NNReal) <= ((b + c : NNReal) : WithTop NNReal). Lifts tail weak monotonicity to WithTop lifetimes.
-- source:
--   Supports tail life WithTop comparisons for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeAddLeCoeV2 (a b c : NNReal) (h : a ≤ b) : ((a + c : NNReal) : WithTop NNReal) ≤ ((b + c : NNReal) : WithTop NNReal) := by sorry
