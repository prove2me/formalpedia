-- Prove2me | Theorems.hex_8d.hex_9f.Thm_sudoku16_xor_84_normalized_weight_22_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_22_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:19.716747+00:00
-- url     : https://prove2.me/theorems/8d9f1abf-a83c-5747-9a0f-64f2811b02ff
-- title:
--   84-clue XOR Sudoku case 20 — weight 22
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 20. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 6, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 20 of the finite classification. Its computational audit entry is `whole-22`, with 197,031 initial clauses and 1,975,390 independently replayed deductions. Input SHA-256 `aee7e03dadb6b37d869b9bd09c54d89e29bec5763cb6a0f5a720233997819987`. Proof stream SHA-256 `05365e1ee2027ee650662a017f8a7d5552c96ca498549830ab436c233b3d95e4`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 20; audit.json, job whole-22.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_22_is_excluded : sudoku16_xor_84_normalized_case 20 := by sorry
