-- Prove2me | Theorems.hex_97.hex_04.Thm_N4Code_swap23_0
-- name    : N4Code.swap23_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:06.432089+00:00
-- url     : https://prove2.me/theorems/97045d72-93e9-593d-a3e2-4bf8e0edd3b8
-- title:
--   N4 Code: swap23 0
-- statement:
--   The N4 Code construction uses the swap23 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3601-L3601
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3601-L3601

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap23_0 : swap23 0 = (0 : Fin 4) := by sorry
