-- Prove2me | Theorems.hex_94.hex_ad.Thm_sudoku16_xor_84_normalized_weight_38_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_38_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:26.087153+00:00
-- url     : https://prove2.me/theorems/94ad0285-b355-52cd-a235-b885e2081ac3
-- title:
--   84-clue XOR Sudoku case 36 — weight 38
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 36. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 6, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 36 of the finite classification. Its computational audit entry is `whole-38`, with 197,031 initial clauses and 906,270 independently replayed deductions. Input SHA-256 `93d4ac66c2cc340c118aa97b6bf4baf13086244acf605304d8d313adb57158b6`. Proof stream SHA-256 `0133969b6f52ef4ed924b8016ecf78f27486e9857d9d402b916b5a16feff74f9`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 36; audit.json, job whole-38.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_38_is_excluded : sudoku16_xor_84_normalized_case 36 := by sorry
