-- Prove2me | Theorems.hex_4d.hex_d9.Thm_N4Code_swap13_0
-- name    : N4Code.swap13_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:09.850883+00:00
-- url     : https://prove2.me/theorems/4dd90e68-18de-4f3a-a50c-e21c57930c5a
-- title:
--   N4 Code: swap13 0
-- statement:
--   The N4 Code construction uses the swap13 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3603-L3603
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3603-L3603

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swap13_0 : swap13 0 = (0 : Fin 4) := by sorry
