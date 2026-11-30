-- Prove2me | Theorems.hex_c4.hex_e1.Thm_N4Code_colVal_convert7to1Code_of_3567
-- name    : N4Code.colVal_convert7to1Code_of_3567
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:17.569729+00:00
-- url     : https://prove2.me/theorems/c4e1ec0a-8638-534e-8e3f-bae66e919e47
-- title:
--   N4 Code: col Val convert7to1 Code of 3567
-- statement:
--   The N4 Code construction uses the col Val convert7to1 Code of 3567 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3652-L3664
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3652-L3664

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_convert7to1Code_of_3567 {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h0 : count C 0 = 0) (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0)
    (t : Fin n) : colVal (convert7to1Code C t) ∈ ({1,3,5,6} : Finset ℕ) := by sorry
