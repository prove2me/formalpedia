-- Prove2me | Theorems.hex_51.hex_11.Thm_N4Code_Y3_empty_iff_cond2
-- name    : N4Code.Y3_empty_iff_cond2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:56.202868+00:00
-- url     : https://prove2.me/theorems/51114b94-f2ce-4b91-b576-c8a165e6d821
-- title:
--   N4 Code: Y3 empty iff cond2
-- statement:
--   The N4 Code construction uses the Y3 empty iff cond2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1500-L1646
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1500-L1646

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_empty_iff_cond2 {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (hEven13 : Even (hammingDist (row0 C) (row2 C)))
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    (∀ y : Word n, ¬ Y3 C t y) ↔
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
        count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) := by sorry
