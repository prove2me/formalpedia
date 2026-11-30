-- Prove2me | Theorems.hex_da.hex_16.Thm_N4Code_rowPermute_fix0_cols17
-- name    : N4Code.rowPermute_fix0_cols17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:08.998699+00:00
-- url     : https://prove2.me/theorems/da16ea5e-a107-50d1-a38f-5427b4b528b0
-- title:
--   N4 Code: row Permute fix0 cols17
-- statement:
--   The N4 Code construction uses the row Permute fix0 cols17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4523-L4551
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4523-L4551

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.rowPermute_fix0_cols17 {n : ℕ} (C : Code n) (ρ : Equiv (Fin 4) (Fin 4))
    (hρ : ρ (0 : Fin 4) = 0)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    ∀ t : Fin n, 1 ≤ colVal (rowPermute ρ (C t)) ∧ colVal (rowPermute ρ (C t)) ≤ 7 := by sorry
