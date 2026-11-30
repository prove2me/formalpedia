-- Prove2me | Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
-- name    : N4Code.linear_count_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:07.923485+00:00
-- url     : https://prove2.me/theorems/88c2b3bb-1f1c-5dfd-99bb-8c921f8395b0
-- title:
--   N4 Code: linear count 5
-- statement:
--   `|5|` of `C(n3,n5,n6)` is `n5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L242-L246
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L242-L246

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_count_5 {n3 n5 n6 : ℕ} : count (linearCode n3 n5 n6) 5 = n5 := by sorry
