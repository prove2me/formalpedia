-- Prove2me | Theorems.hex_73.hex_97.Thm_N4Code_rho26_col2
-- name    : N4Code.rho26_col2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:45.367456+00:00
-- url     : https://prove2.me/theorems/7397a83b-34df-4cf0-97a4-2f74950b4b17
-- title:
--   N4 Code: rho26 col2
-- statement:
--   The N4 Code construction uses the rho26 col2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2253-L2253
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2253-L2253

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.rho26_col2 : rowPermute rho26 (colOfNat 2) = col1 := by sorry
