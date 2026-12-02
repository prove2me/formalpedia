-- Prove2me | Theorems.hex_78.hex_8b.Thm_sudoku16_xor_84_normalized_weight_21_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_21_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:19.902476+00:00
-- url     : https://prove2.me/theorems/788b656a-57cb-591a-a6e6-b6a8bc63a079
-- title:
--   84-clue XOR Sudoku case 19 — weight 21
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 19. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 19 of the finite classification. Its computational audit entry is `whole-21`, with 197,031 initial clauses and 2,349,945 independently replayed deductions. Input SHA-256 `7f0f46af3afaf8f0310f35f1efbde92a2fd533518c4491f1899f888810d40c52`. Proof stream SHA-256 `babadd689ed8f398c9bb4de30f6479f92fa961509b66dba587a0b71535dc7fec`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 19; audit.json, job whole-21.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_21_is_excluded : sudoku16_xor_84_normalized_case 19 := by sorry
