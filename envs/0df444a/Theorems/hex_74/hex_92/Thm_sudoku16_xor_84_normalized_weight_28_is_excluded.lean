-- Prove2me | Theorems.hex_74.hex_92.Thm_sudoku16_xor_84_normalized_weight_28_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_28_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:21.850277+00:00
-- url     : https://prove2.me/theorems/749234ed-2100-50c1-aaaf-a63034da7342
-- title:
--   84-clue XOR Sudoku case 26 — weight 28
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 26. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 26 of the finite classification. Its computational audit entry is `whole-28`, with 198,467 initial clauses and 620,580 independently replayed deductions. Input SHA-256 `8bb1aa9520d57ad9b318cc78d4804af13dfcbfed4b25b805fb37e2be2be3da1b`. Proof stream SHA-256 `6e53236d63d25c06ad3fd8b35a9b8cad1455887b5c560b110d8e4b8861e5993c`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 26; audit.json, job whole-28.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_28_is_excluded : sudoku16_xor_84_normalized_case 26 := by sorry
