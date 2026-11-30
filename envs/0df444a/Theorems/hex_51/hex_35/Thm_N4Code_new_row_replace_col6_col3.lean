-- Prove2me | Theorems.hex_51.hex_35.Thm_N4Code_new_row_replace_col6_col3
-- name    : N4Code.new_row_replace_col6_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:13.626716+00:00
-- url     : https://prove2.me/theorems/51350c08-74d2-4518-bfe2-017a019ba4e8
-- title:
--   N4 Code: new row replace col6 col3
-- statement:
--   The N4 Code construction uses the new row replace col6 col3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4199-L4229
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4199-L4229

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.new_row_replace_col6_col3 {n : ℕ} (C : Code n) (t : Fin n) (hn : 2 ≤ n)
    (hall : ∀ u, C u = col6) :
    ∀ j : Fin 4, row C j ≠ row (replaceColumn C t col3) 3 := by sorry
