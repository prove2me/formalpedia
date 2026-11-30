-- Prove2me | Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
-- name    : N4Code.linear_equiv_linearCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:33.392436+00:00
-- url     : https://prove2.me/theorems/5f896875-a931-5f58-96de-f8ed8a7d8696
-- title:
--   N4 Code: linear equiv linear Code
-- statement:
--   A linear code with no zero columns is equivalent to the canonical
--   `linearCode` with its counts (group the type-3, type-5, type-6 columns by a
--   column permutation).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6890-L7236
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6890-L7236

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_equiv_linearCode {n : ℕ} (C : Code n) (hlin : IsLinear C) (hz : count C 0 = 0) :
    let _m := count C 3 + count C 5 + count C 6
    Equivalent C (cast (congrArg Code (linear_count_sum_eq C hlin hz))
      (linearCode (count C 3) (count C 5) (count C 6))) := by sorry
