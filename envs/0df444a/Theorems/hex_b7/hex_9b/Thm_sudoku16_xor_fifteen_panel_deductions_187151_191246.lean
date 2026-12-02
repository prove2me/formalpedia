-- Prove2me | Theorems.hex_b7.hex_9b.Thm_sudoku16_xor_fifteen_panel_deductions_187151_191246
-- name    : sudoku16_xor_fifteen_panel_deductions_187151_191246
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T09:54:44.858848+00:00
-- url     : https://prove2.me/theorems/b79b75f1-48ef-5dae-b53b-d4d8e5b397e4
-- title:
--   Fifteen-panel Sudoku refutation, clauses 187151 through 191246
-- statement:
--   Fix any truth assignment to the 256 clue positions. If it satisfies all certificate clauses with indices below 187151, then it also satisfies every clause below 191247. These 4,096 deductions form a consecutive interval of the [fifteen-panel obstruction](https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439).
-- source:
--   https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439

import Definitions.hex_4b.hex_70.Def_sudoku16_xor_fifteen_panel_clause_satisfied

theorem sudoku16_xor_fifteen_panel_deductions_187151_191246 (truth : Nat → Prop) (before : ∀ i < 187151, sudoku16_xor_fifteen_panel_clause_satisfied truth i) : ∀ i < 191247, sudoku16_xor_fifteen_panel_clause_satisfied truth i := by sorry
