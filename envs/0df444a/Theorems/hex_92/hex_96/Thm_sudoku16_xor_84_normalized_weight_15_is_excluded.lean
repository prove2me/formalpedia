-- Prove2me | Theorems.hex_92.hex_96.Thm_sudoku16_xor_84_normalized_weight_15_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_15_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:18.175967+00:00
-- url     : https://prove2.me/theorems/92968f64-c03d-504e-a6b7-41ed6ba21c6c
-- title:
--   84-clue XOR Sudoku case 13 — weight 15
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 13. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 6, 5, 5, 5, 6, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 13 of the finite classification. Its computational audit entry is `whole-15`, with 197,031 initial clauses and 2,835,564 independently replayed deductions. Input SHA-256 `9997a70c7c79174a9f11df5cfea4a3588419ae7b4f9308c20f026cb2a762488d`. Proof stream SHA-256 `ac1622b8fddaca2923a2531aea3a876482d283b317afabcae073bc5225872377`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 13; audit.json, job whole-15.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_15_is_excluded : sudoku16_xor_84_normalized_case 13 := by sorry
