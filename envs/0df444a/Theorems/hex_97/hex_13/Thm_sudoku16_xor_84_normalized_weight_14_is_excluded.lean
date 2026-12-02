-- Prove2me | Theorems.hex_97.hex_13.Thm_sudoku16_xor_84_normalized_weight_14_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_14_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:17.788843+00:00
-- url     : https://prove2.me/theorems/9713aa40-7187-56b5-b08b-4a8ec0c24381
-- title:
--   84-clue XOR Sudoku case 12 — weight 14
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 12. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 6, 5, 5, 6, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 12 of the finite classification. Its computational audit entry is `whole-14`, with 197,031 initial clauses and 1,689,727 independently replayed deductions. Input SHA-256 `56c3572a7ad940777b45de0992ad3fa71f9ca12266d141e63766ae742ea3b558`. Proof stream SHA-256 `27be32c2cb160b0ad4adbbec58a87a53af857d8e022f094eca0bdb8a8093a3fa`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 12; audit.json, job whole-14.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_14_is_excluded : sudoku16_xor_84_normalized_case 12 := by sorry
