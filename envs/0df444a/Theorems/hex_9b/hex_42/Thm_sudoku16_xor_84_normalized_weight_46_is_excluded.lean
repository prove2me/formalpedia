-- Prove2me | Theorems.hex_9b.hex_42.Thm_sudoku16_xor_84_normalized_weight_46_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_46_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:27.942519+00:00
-- url     : https://prove2.me/theorems/9b4275f7-7f5e-572c-ae8e-9fec9c3cf2e9
-- title:
--   84-clue XOR Sudoku case 43 — weight 46
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 43. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 7, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 43 of the finite classification. Its computational audit entry is `whole-46`, with 198,467 initial clauses and 876,643 independently replayed deductions. Input SHA-256 `dc507327be2f5ebfedf5c6721848d7b916814012db7d30d2d6298ff8b6731d51`. Proof stream SHA-256 `c1073afd260395b8f6c7fe6f51551fef783d7d9d6796e0fa5ab8778126da0e21`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 43; audit.json, job whole-46.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_46_is_excluded : sudoku16_xor_84_normalized_case 43 := by sorry
