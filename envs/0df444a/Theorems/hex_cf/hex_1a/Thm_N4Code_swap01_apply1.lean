-- Prove2me | Theorems.hex_cf.hex_1a.Thm_N4Code_swap01_apply1
-- name    : N4Code.swap01_apply1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:29.708797+00:00
-- url     : https://prove2.me/theorems/cf1aa218-b08d-493e-ade4-efaa8f5a14fe
-- title:
--   N4 Code: swap01 apply1
-- statement:
--   The N4 Code construction uses the swap01 apply1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1683-L1683
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1683-L1683

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap01_apply1 : swap01 1 = (0 : Fin 4) := by sorry
