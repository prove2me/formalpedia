-- Prove2me | Theorems.hex_6e.hex_16.Thm_N4Code_swapVal01_6
-- name    : N4Code.swapVal01_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:37.466932+00:00
-- url     : https://prove2.me/theorems/6e16914f-d60c-4c44-8a65-058d0a837485
-- title:
--   N4 Code: swap Val01 6
-- statement:
--   The N4 Code construction uses the swap Val01 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4447-L4447
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4447-L4447

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swapVal01_6 : swapVal01 6 = 5 := by sorry
