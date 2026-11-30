-- Prove2me | Theorems.hex_c4.hex_a6.Thm_N4Code_swapVal01_1
-- name    : N4Code.swapVal01_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:31.560958+00:00
-- url     : https://prove2.me/theorems/c4a68e65-5da7-5600-a91a-c332dd4d983a
-- title:
--   N4 Code: swap Val01 1
-- statement:
--   The N4 Code construction uses the swap Val01 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4441-L4441
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4441-L4441

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swapVal01_1 : swapVal01 1 = 1 := by sorry
