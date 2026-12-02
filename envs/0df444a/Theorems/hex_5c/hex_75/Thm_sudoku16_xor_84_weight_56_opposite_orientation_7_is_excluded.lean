-- Prove2me | Theorems.hex_5c.hex_75.Thm_sudoku16_xor_84_weight_56_opposite_orientation_7_is_excluded
-- name    : sudoku16_xor_84_weight_56_opposite_orientation_7_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:36.095695+00:00
-- url     : https://prove2.me/theorems/5c75e9e7-39d7-5c4b-9c27-5af23c53bdae
-- title:
--   84-clue XOR Sudoku case 70 — weight 56, opposite orientation 7
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 70. The first partition has normalized weight 56. In the opposite partition, the six-clue panels occupy exactly mask number 7 in the published list of eight masks, with five clues in every other panel. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 70 of the finite classification. Its computational audit entry is `transversal-7`, with 31,239 initial clauses and 1,269,474 independently replayed deductions. Input SHA-256 `60db63f4afabb612e6d8bbd3110355082a480b071ec2cc22219a748dd8617501`. Proof stream SHA-256 `65c1344cfee0b36b86b2a7718ac44c5d6676d9078ddbf436041d5703b37a44da`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 70; audit.json, job transversal-7.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_weight_56_opposite_orientation_7_is_excluded : sudoku16_xor_84_normalized_case 70 := by sorry
