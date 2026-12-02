-- Prove2me | Theorems.hex_c1.hex_6f.Thm_sudoku16_xor_84_normalized_weight_11_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_11_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:16.124439+00:00
-- url     : https://prove2.me/theorems/c16f1b20-e624-52e7-a9e2-85fdaf6cac92
-- title:
--   84-clue XOR Sudoku case 11 — weight 11
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 11. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 11 of the finite classification. Its computational audit entry is `whole-11`, with 198,467 initial clauses and 457,489 independently replayed deductions. Input SHA-256 `0dc95dff02dfab85ef878d5bb8b672e7884e67ee185be5881d6f97ed5e2fe024`. Proof stream SHA-256 `6fa390c883699e292b0465b00f6f480951042e5797123d0d6925fa22384796f7`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 11; audit.json, job whole-11.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_11_is_excluded : sudoku16_xor_84_normalized_case 11 := by sorry
