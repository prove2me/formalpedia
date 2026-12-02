-- Prove2me | Theorems.hex_95.hex_2c.Thm_sudoku16_xor_84_normalized_weight_23_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_23_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:19.447411+00:00
-- url     : https://prove2.me/theorems/952cfe37-1cab-58a0-9b73-4bc3ba4d02bc
-- title:
--   84-clue XOR Sudoku case 21 — weight 23
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 21. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 6. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 21 of the finite classification. Its computational audit entry is `whole-23`, with 197,031 initial clauses and 2,800,582 independently replayed deductions. Input SHA-256 `71194a7cce56759b6e79151e90573e8925b18d2070a2f4c7185dd5a95970b791`. Proof stream SHA-256 `67d28b2cdda8de3d3f477fd94ba279f871845fc94bd0cfd860e83c19f3d03855`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 21; audit.json, job whole-23.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_23_is_excluded : sudoku16_xor_84_normalized_case 21 := by sorry
