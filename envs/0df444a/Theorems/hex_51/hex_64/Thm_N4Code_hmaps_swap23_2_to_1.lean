-- Prove2me | Theorems.hex_51.hex_64.Thm_N4Code_hmaps_swap23_2_to_1
-- name    : N4Code.hmaps_swap23_2_to_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:54.124479+00:00
-- url     : https://prove2.me/theorems/5164651c-0039-43b4-a24a-096898e7485a
-- title:
--   N4 Code: hmaps swap23 2 to 1
-- statement:
--   The N4 Code construction uses the hmaps swap23 2 to 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3558-L3561
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3558-L3561

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hmaps_swap23_2_to_1 (v : ℕ) (hv : v ∈ ({1,2,3,4,5,6,7} : Finset ℕ)) :
    colVal (rowPermute swap23 (colOfNat v)) = 1 ↔ v = 2 := by sorry
