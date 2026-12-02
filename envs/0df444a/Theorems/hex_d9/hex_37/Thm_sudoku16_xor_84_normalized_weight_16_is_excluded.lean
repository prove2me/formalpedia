-- Prove2me | Theorems.hex_d9.hex_37.Thm_sudoku16_xor_84_normalized_weight_16_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_16_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:17.981207+00:00
-- url     : https://prove2.me/theorems/d9370c70-46dc-5823-a6e1-bda142f28e68
-- title:
--   84-clue XOR Sudoku case 14 — weight 16
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 14. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 14 of the finite classification. Its computational audit entry is `whole-16`, with 197,031 initial clauses and 8,004,531 independently replayed deductions. Input SHA-256 `843a6e40de5994262032d6bf80b81c9a0ba0bc86f2b355afd20db7623f5a44c9`. Proof stream SHA-256 `897cbc5b0166933375891e148dce56787a4e2b0e22858fad72c67fea7761c423`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 14; audit.json, job whole-16.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_16_is_excluded : sudoku16_xor_84_normalized_case 14 := by sorry
