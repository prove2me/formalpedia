-- Prove2me | Theorems.hex_a6.hex_af.Thm_sudoku16_xor_fifteen_panel_deductions_133903_137998
-- name    : sudoku16_xor_fifteen_panel_deductions_133903_137998
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T09:43:26.754161+00:00
-- url     : https://prove2.me/theorems/a6afd394-063d-5bb9-9b30-4822bada9143
-- title:
--   Fifteen-panel Sudoku refutation, clauses 133903 through 137998
-- statement:
--   Fix any truth assignment to the 256 clue positions. If it satisfies all certificate clauses with indices below 133903, then it also satisfies every clause below 137999. These 4,096 deductions form a consecutive interval of the [fifteen-panel obstruction](https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439).
-- source:
--   https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439

import Definitions.hex_4b.hex_70.Def_sudoku16_xor_fifteen_panel_clause_satisfied

theorem sudoku16_xor_fifteen_panel_deductions_133903_137998 (truth : Nat → Prop) (before : ∀ i < 133903, sudoku16_xor_fifteen_panel_clause_satisfied truth i) : ∀ i < 137999, sudoku16_xor_fifteen_panel_clause_satisfied truth i := by sorry
