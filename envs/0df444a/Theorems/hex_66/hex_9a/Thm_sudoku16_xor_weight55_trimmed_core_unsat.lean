-- Prove2me | Theorems.hex_66.hex_9a.Thm_sudoku16_xor_weight55_trimmed_core_unsat
-- name    : sudoku16_xor_weight55_trimmed_core_unsat
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:55:35.54842+00:00
-- url     : https://prove2.me/theorems/669acfd9-a64d-553f-974b-9631848781dd
-- title:
--   Unsatisfiability of the 16,854-clause weight-55 core
-- statement:
--   No Boolean assignment satisfies the 16,854 initial clause masks used by the trimmed reverse-unit-propagation refutation for the weight-55 two-cell trace formula. Each mask encodes positive and negative literals in consecutive bit positions.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table

theorem sudoku16_xor_weight55_trimmed_core_unsat : ∀ a : Nat → Bool, ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by sorry
