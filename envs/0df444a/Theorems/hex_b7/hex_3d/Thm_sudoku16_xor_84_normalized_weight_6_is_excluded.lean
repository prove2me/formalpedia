-- Prove2me | Theorems.hex_b7.hex_3d.Thm_sudoku16_xor_84_normalized_weight_6_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_6_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.172463+00:00
-- url     : https://prove2.me/theorems/b73d55b0-b317-50d1-9cdd-473b53ae0bd4
-- title:
--   84-clue XOR Sudoku case 6 — weight 6
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 6. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 6, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 6 of the finite classification. Its computational audit entry is `whole-6`, with 197,031 initial clauses and 2,980,500 independently replayed deductions. Input SHA-256 `7560faffdcb4791c7b96b7fa46669a453932b7de51a0553ec26c9e9d84518895`. Proof stream SHA-256 `a93be50ea8f26196ba00af6cd8d7455443ec0959f494c44dbf506065e5b205ef`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 6; audit.json, job whole-6.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_6_is_excluded : sudoku16_xor_84_normalized_case 6 := by sorry
