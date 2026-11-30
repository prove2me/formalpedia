-- Prove2me | Theorems.hex_7c.hex_6b.Thm_N4Code_universalStrictBetter_of_rows_subset
-- name    : N4Code.universalStrictBetter_of_rows_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:09.465486+00:00
-- url     : https://prove2.me/theorems/7c6bd4ba-7897-42c7-9b5b-31241875d1e4
-- title:
--   N4 Code: universal Strict Better of rows subset
-- statement:
--   The N4 Code construction uses the universal Strict Better of rows subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4101-L4122
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4101-L4122

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.universalStrictBetter_of_rows_subset {n : ℕ} (C C' : Code n)
    (hsup : ∀ j : Fin 4, ∃ j' : Fin 4, row C j = row C' j')
    (hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row C' j') :
    UniversalStrictBetter C' C := by sorry
