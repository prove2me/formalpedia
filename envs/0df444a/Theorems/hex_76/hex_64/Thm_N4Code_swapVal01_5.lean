-- Prove2me | Theorems.hex_76.hex_64.Thm_N4Code_swapVal01_5
-- name    : N4Code.swapVal01_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:36.551808+00:00
-- url     : https://prove2.me/theorems/7664a9ed-01c4-49cf-8359-f304006ed935
-- title:
--   N4 Code: swap Val01 5
-- statement:
--   The N4 Code construction uses the swap Val01 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4445-L4445
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4445-L4445

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swapVal01_5 : swapVal01 5 = 6 := by sorry
