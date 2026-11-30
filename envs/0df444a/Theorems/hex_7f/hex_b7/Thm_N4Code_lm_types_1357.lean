-- Prove2me | Theorems.hex_7f.hex_b7.Thm_N4Code_lm_types_1357
-- name    : N4Code.lm_types_1357
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:05.864343+00:00
-- url     : https://prove2.me/theorems/7fb71cad-8ed8-4932-a9ce-ca79da7ee4ff
-- title:
--   N4 Code: lm types 1357
-- statement:
--   With |2|=|4|=|6|=0, the columns of a {1..7}-code have types in {1,3,5,7}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4781-L4793
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4781-L4793

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_types_1357 (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : count C 2 = 0) (h4 : count C 4 = 0) (h6 : count C 6 = 0) (t : Fin n) :
    colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7 := by sorry
