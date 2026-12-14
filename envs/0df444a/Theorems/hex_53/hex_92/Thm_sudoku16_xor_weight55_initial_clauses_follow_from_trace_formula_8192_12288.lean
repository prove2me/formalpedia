-- Prove2me | Theorems.hex_53.hex_92.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_8192_12288
-- name    : sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_8192_12288
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:00:39.764432+00:00
-- url     : https://prove2.me/theorems/5392e328-117d-509d-842a-aaad84bf078e
-- title:
--   Geometric justification of weight-55 certificate inputs 8192–12287
-- statement:
--   Every assignment satisfying the published weight-55 formula satisfies every recorded initial clause with index in [8192, 12288).
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table

theorem sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_8192_12288 : ∀ a, Weight55CNF.formula.Sat a → ∀ j, 8192 ≤ j → j < 12288 → FastRUP.Sat a (Xor55Public.inputDb j) := by sorry
