-- Prove2me | Theorems.hex_c3.hex_d6.Thm_sudoku16_xor_84_normalized_weight_18_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_18_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:18.587152+00:00
-- url     : https://prove2.me/theorems/c3d62f16-b494-5d12-8d7e-194bb3084ea3
-- title:
--   84-clue XOR Sudoku case 16 — weight 18
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 16. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 6, 6, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 16 of the finite classification. Its computational audit entry is `whole-18`, with 197,031 initial clauses and 2,461,511 independently replayed deductions. Input SHA-256 `9288df0538d7f18ff2cd5db0fae145761f6b0153247e704c8a37a419f6815906`. Proof stream SHA-256 `00b103831af5722a5ba404904def9599c09a29ad6e436c626efd18703c6091b2`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 16; audit.json, job whole-18.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_18_is_excluded : sudoku16_xor_84_normalized_case 16 := by sorry
