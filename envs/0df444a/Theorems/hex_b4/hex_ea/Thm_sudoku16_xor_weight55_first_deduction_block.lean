-- Prove2me | Theorems.hex_b4.hex_ea.Thm_sudoku16_xor_weight55_first_deduction_block
-- name    : sudoku16_xor_weight55_first_deduction_block
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:59:04.849508+00:00
-- url     : https://prove2.me/theorems/b4eaafd8-7e87-515e-b383-ae0e72b52955
-- title:
--   First 3,626 reverse-unit deductions of the weight-55 refutation
-- statement:
--   In the weight-55 certificate any assignment satisfying the first 16,854 input masks also satisfies all 3,626 derived masks through index 20,479.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table

theorem sudoku16_xor_weight55_first_deduction_block : ∀ a : Nat → Bool, (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) → ∀ j < 20480, FastRUP.Sat a (Xor55Public.inputDb j) := by sorry
