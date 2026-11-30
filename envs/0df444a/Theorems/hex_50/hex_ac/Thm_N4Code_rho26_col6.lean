-- Prove2me | Theorems.hex_50.hex_ac.Thm_N4Code_rho26_col6
-- name    : N4Code.rho26_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:41.453339+00:00
-- url     : https://prove2.me/theorems/50acb1aa-39fc-439d-b111-1d597e26c8e8
-- title:
--   N4 Code: rho26 col6
-- statement:
--   The N4 Code construction uses the rho26 col6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2255-L2255
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2255-L2255

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.rho26_col6 : rowPermute rho26 col6 = col3 := by sorry
