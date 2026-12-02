-- Prove2me | Theorems.hex_5b.hex_88.Thm_sudoku16_xor_84_normalized_weight_32_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_32_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:22.427466+00:00
-- url     : https://prove2.me/theorems/5b8864ad-aa4c-5961-81af-22fead0ab6ca
-- title:
--   84-clue XOR Sudoku case 30 — weight 32
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 30. The sixteen panel sizes, in normalized order, are 6, 7, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 30 of the finite classification. Its computational audit entry is `whole-32`, with 198,467 initial clauses and 471,031 independently replayed deductions. Input SHA-256 `3798bcb0522b8341cd1e1cb9dd9fe67fcd7ac67436a50a4a07395c94e10a3802`. Proof stream SHA-256 `dc388c3b33a35bc5dbeb13ed166775cd5a70a2393b1f97f87130fab119959381`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 30; audit.json, job whole-32.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_32_is_excluded : sudoku16_xor_84_normalized_case 30 := by sorry
