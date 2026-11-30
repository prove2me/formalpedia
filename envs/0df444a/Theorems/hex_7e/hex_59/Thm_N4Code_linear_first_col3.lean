-- Prove2me | Theorems.hex_7e.hex_59.Thm_N4Code_linear_first_col3
-- name    : N4Code.linear_first_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:12.888912+00:00
-- url     : https://prove2.me/theorems/7e5979ce-8a50-45bc-a5f5-3117a11b9590
-- title:
--   N4 Code: linear first col3
-- statement:
--   The first column of a linear code with n3 > 0 is a type-3 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2272-L2276
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2272-L2276

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_first_col3 {n3 n5 n6 : ℕ} (hn3 : 0 < n3) :
    (⟨0, by omega⟩ : Fin (n3 + n5 + n6)) ∈ fiber (linearCode n3 n5 n6) 3 := by sorry
