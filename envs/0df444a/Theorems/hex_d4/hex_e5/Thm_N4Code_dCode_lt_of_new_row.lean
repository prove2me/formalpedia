-- Prove2me | Theorems.hex_d4.hex_e5.Thm_N4Code_dCode_lt_of_new_row
-- name    : N4Code.dCode_lt_of_new_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:03.23134+00:00
-- url     : https://prove2.me/theorems/d4e56fe8-2b5a-53b8-b516-ca7aea1dd09d
-- title:
--   N4 Code: d Code lt of new row
-- statement:
--   The N4 Code construction uses the d Code lt of new row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4085-L4099
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4085-L4099

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dCode_lt_of_new_row {n : ℕ} (C C' : Code n) (j' : Fin 4)
    (hnew : ∀ j : Fin 4, row C j ≠ row C' j') :
    dCode C' (row C' j') < dCode C (row C' j') := by sorry
