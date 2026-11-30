-- Prove2me | Theorems.hex_75.hex_ed.Thm_N4Code_lm_types_3567
-- name    : N4Code.lm_types_3567
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:58.988958+00:00
-- url     : https://prove2.me/theorems/75edc0aa-d6d1-5673-8975-263c391f0e04
-- title:
--   N4 Code: lm types 3567
-- statement:
--   With |1|=|2|=|4|=0, the columns of a {1..7}-code have types in {3,5,6,7}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4751-L4763
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4751-L4763

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_types_3567 (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0) (t : Fin n) :
    colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 ∨ colVal (C t) = 7 := by sorry
