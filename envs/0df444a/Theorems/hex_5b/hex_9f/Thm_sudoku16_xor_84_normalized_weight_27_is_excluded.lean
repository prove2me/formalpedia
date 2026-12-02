-- Prove2me | Theorems.hex_5b.hex_9f.Thm_sudoku16_xor_84_normalized_weight_27_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_27_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:21.523019+00:00
-- url     : https://prove2.me/theorems/5b9f488b-3c8f-50a3-a9a1-a23cc687048e
-- title:
--   84-clue XOR Sudoku case 25 — weight 27
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 25. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 25 of the finite classification. Its computational audit entry is `whole-27`, with 197,031 initial clauses and 650,948 independently replayed deductions. Input SHA-256 `ee7c718dc2465854ef234ff07b5ae5e51b685f83f9b4f64ae8d67e2a45015705`. Proof stream SHA-256 `82d7490205a82d97b97f726805679681ea8d5a37006c6152c80cb1880cf1a326`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 25; audit.json, job whole-27.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_27_is_excluded : sudoku16_xor_84_normalized_case 25 := by sorry
