-- Prove2me | Theorems.hex_ad.hex_54.Thm_sudoku16_xor_84_normalized_weight_5_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_5_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.156504+00:00
-- url     : https://prove2.me/theorems/ad5402e9-199f-583e-8b5a-80f53864918b
-- title:
--   84-clue XOR Sudoku case 5 — weight 5
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 5. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 5 of the finite classification. Its computational audit entry is `whole-5`, with 197,031 initial clauses and 4,255,574 independently replayed deductions. Input SHA-256 `da1950abf159b5e00faf483ac6f665906c41e1bb9d87a45ca60e600b3a4d14bf`. Proof stream SHA-256 `dc5a0dcaa9791defa72889c4bfdfd868252b5871cf0e3011e1aec08b74e5b9ef`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 5; audit.json, job whole-5.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_5_is_excluded : sudoku16_xor_84_normalized_case 5 := by sorry
