-- Prove2me | Theorems.hex_5b.hex_ee.Thm_sudoku16_xor_84_weight_56_opposite_orientation_2_is_excluded
-- name    : sudoku16_xor_84_weight_56_opposite_orientation_2_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:34.706295+00:00
-- url     : https://prove2.me/theorems/5bee8422-74f6-501b-9271-bb4022e0bf36
-- title:
--   84-clue XOR Sudoku case 65 — weight 56, opposite orientation 2
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 65. The first partition has normalized weight 56. In the opposite partition, the six-clue panels occupy exactly mask number 2 in the published list of eight masks, with five clues in every other panel. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 65 of the finite classification. Its computational audit entry is `transversal-2`, with 30,891 initial clauses and 904,340 independently replayed deductions. Input SHA-256 `2ff7bf59014dd360a70e9b9f1586fd1e715372b2fde2b56ffb1fbc93cf0e4801`. Proof stream SHA-256 `a4d3fbd8e8b3f01fa6bf6cf97ff132e07614cda0fed1777691b28cebd009f3fe`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 65; audit.json, job transversal-2.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_weight_56_opposite_orientation_2_is_excluded : sudoku16_xor_84_normalized_case 65 := by sorry
