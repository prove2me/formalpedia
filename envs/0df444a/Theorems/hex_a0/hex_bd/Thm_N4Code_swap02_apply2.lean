-- Prove2me | Theorems.hex_a0.hex_bd.Thm_N4Code_swap02_apply2
-- name    : N4Code.swap02_apply2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:24.51562+00:00
-- url     : https://prove2.me/theorems/a0bda654-b5fb-4eca-b8a4-6fc7503d84c8
-- title:
--   N4 Code: swap02 apply2
-- statement:
--   The N4 Code construction uses the swap02 apply2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2912-L2912
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2912-L2912

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap02_apply2 : swap02 2 = (0 : Fin 4) := by sorry
