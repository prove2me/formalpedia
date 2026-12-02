-- Prove2me | Theorems.hex_bb.hex_13.Thm_sudoku16_xor_fifteen_panel_deductions_146191_150286
-- name    : sudoku16_xor_fifteen_panel_deductions_146191_150286
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T09:47:52.012189+00:00
-- url     : https://prove2.me/theorems/bb130c93-3dcd-572c-b583-fc0571903ff8
-- title:
--   Fifteen-panel Sudoku refutation, clauses 146191 through 150286
-- statement:
--   Fix any truth assignment to the 256 clue positions. If it satisfies all certificate clauses with indices below 146191, then it also satisfies every clause below 150287. These 4,096 deductions form a consecutive interval of the [fifteen-panel obstruction](https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439).
-- source:
--   https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439

import Definitions.hex_4b.hex_70.Def_sudoku16_xor_fifteen_panel_clause_satisfied

theorem sudoku16_xor_fifteen_panel_deductions_146191_150286 (truth : Nat → Prop) (before : ∀ i < 146191, sudoku16_xor_fifteen_panel_clause_satisfied truth i) : ∀ i < 150287, sudoku16_xor_fifteen_panel_clause_satisfied truth i := by sorry
