-- Prove2me | Theorems.hex_d9.hex_f6.Thm_N4Code_linear_sum_counts
-- name    : N4Code.linear_sum_counts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:19.800222+00:00
-- url     : https://prove2.me/theorems/d9f65317-626c-4291-b50e-30578650c0c4
-- title:
--   N4 Code: linear sum counts
-- statement:
--   In a linear code, the counts of types 3, 5, 6 sum to `n − |0|`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8753-L8783
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8753-L8783

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_sum_counts {n : ℕ} {C : Code n} (hC : IsLinear C) :
    count C 3 + count C 5 + count C 6 = n - count C 0 := by sorry
