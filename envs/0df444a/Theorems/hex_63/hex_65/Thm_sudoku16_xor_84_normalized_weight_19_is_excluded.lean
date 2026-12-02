-- Prove2me | Theorems.hex_63.hex_65.Thm_sudoku16_xor_84_normalized_weight_19_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_19_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:19.157039+00:00
-- url     : https://prove2.me/theorems/6365fe57-1e24-57d6-8d17-291e3d6f7c0c
-- title:
--   84-clue XOR Sudoku case 17 — weight 19
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 17. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 17 of the finite classification. Its computational audit entry is `whole-19`, with 197,031 initial clauses and 1,990,281 independently replayed deductions. Input SHA-256 `4fdd104cbb30f0ef5056aeb333b2fc9c98ee702ec1fc1a7488c4c0c6efd6df6e`. Proof stream SHA-256 `a800f11eab1b50ac8c3c2abbda497ceb4c55260792ba6e3d96bad9a6a1a93ea4`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 17; audit.json, job whole-19.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_19_is_excluded : sudoku16_xor_84_normalized_case 17 := by sorry
