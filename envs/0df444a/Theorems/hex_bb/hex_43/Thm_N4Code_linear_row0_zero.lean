-- Prove2me | Theorems.hex_bb.hex_43.Thm_N4Code_linear_row0_zero
-- name    : N4Code.linear_row0_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:44.852718+00:00
-- url     : https://prove2.me/theorems/bb43d0a6-a7a2-44b6-a50a-2ebda3ac06d7
-- title:
--   N4 Code: linear row0 zero
-- statement:
--   The first row of a linear code is the zero row.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L271-L278
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L271-L278

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_row0_zero {n3 n5 n6 : ℕ} :
    row (linearCode n3 n5 n6) ⟨0, by decide⟩ = fun _ : Fin (n3 + n5 + n6) => false := by sorry
