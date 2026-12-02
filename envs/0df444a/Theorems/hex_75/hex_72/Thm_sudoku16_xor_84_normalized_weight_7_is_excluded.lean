-- Prove2me | Theorems.hex_75.hex_72.Thm_sudoku16_xor_84_normalized_weight_7_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_7_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.294264+00:00
-- url     : https://prove2.me/theorems/7572ac05-c12e-5ee8-881d-fe2f9c742c81
-- title:
--   84-clue XOR Sudoku case 7 — weight 7
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 7. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 7 of the finite classification. Its computational audit entry is `whole-7`, with 197,031 initial clauses and 589,931 independently replayed deductions. Input SHA-256 `967c7432bb3c41999470d2d045b13bad57b2699b56ba6efcb132d2eb6bbffda8`. Proof stream SHA-256 `b3e62176dcd01146857b968eadf2bc3473c1acd24dabfd90832993875297185e`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 7; audit.json, job whole-7.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_7_is_excluded : sudoku16_xor_84_normalized_case 7 := by sorry
