-- Prove2me | Theorems.hex_ad.hex_97.Thm_sudoku16_xor_84_normalized_weight_24_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_24_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:19.902142+00:00
-- url     : https://prove2.me/theorems/ad972f1b-af31-5f31-8bc3-50c48df1e83f
-- title:
--   84-clue XOR Sudoku case 22 — weight 24
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 22. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 22 of the finite classification. Its computational audit entry is `whole-24`, with 198,467 initial clauses and 486,233 independently replayed deductions. Input SHA-256 `c8d7180ed12c824bae51dd4a2b9b677202ae14df71dc60b63da47ed5f9ec8ea4`. Proof stream SHA-256 `fed11e1582750ab4e3278f907886e72c71847569f8fa195a5f374dd02a04c7db`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 22; audit.json, job whole-24.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_24_is_excluded : sudoku16_xor_84_normalized_case 22 := by sorry
