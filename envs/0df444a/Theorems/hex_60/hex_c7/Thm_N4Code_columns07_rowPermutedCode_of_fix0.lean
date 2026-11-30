-- Prove2me | Theorems.hex_60.hex_c7.Thm_N4Code_columns07_rowPermutedCode_of_fix0
-- name    : N4Code.columns07_rowPermutedCode_of_fix0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:03.777933+00:00
-- url     : https://prove2.me/theorems/60c70d31-6528-545a-a609-07914f508193
-- title:
--   N4 Code: columns07 row Permuted Code of fix0
-- statement:
--   The N4 Code construction uses the columns07 row Permuted Code of fix0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3593-L3598
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3593-L3598

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.columns07_rowPermutedCode_of_fix0 {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n)
    (h07 : Columns07 C) (hρ0 : ρ 0 = 0) : Columns07 (rowPermutedCode ρ C) := by sorry
