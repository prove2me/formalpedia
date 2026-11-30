-- Prove2me | Theorems.hex_bc.hex_75.Thm_N4Code_rho15_col5
-- name    : N4Code.rho15_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:35.737864+00:00
-- url     : https://prove2.me/theorems/bc7582e6-473f-4c82-96e8-b84924718f10
-- title:
--   N4 Code: rho15 col5
-- statement:
--   The N4 Code construction uses the rho15 col5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2246-L2246
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2246-L2246

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.rho15_col5 : rowPermute rho15 col5 = col3 := by sorry
