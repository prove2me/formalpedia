-- Prove2me | Theorems.hex_61.hex_ca.Thm_sudoku16_xor_84_normalized_weight_31_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_31_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:22.158314+00:00
-- url     : https://prove2.me/theorems/61ca2da4-2a8f-535a-945d-f57a9b1f83dc
-- title:
--   84-clue XOR Sudoku case 29 — weight 31
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 29. The sixteen panel sizes, in normalized order, are 6, 7, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 29 of the finite classification. Its computational audit entry is `whole-31`, with 198,467 initial clauses and 896,019 independently replayed deductions. Input SHA-256 `6b9ccc94f41c7f19ee61db7ad007fc59895b0c38e3cd5856e0ba1635ec34c334`. Proof stream SHA-256 `296aee6cb88feaeff131119c5a9586e15b828392d390ddeedb0ecad1a6d76578`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 29; audit.json, job whole-31.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_31_is_excluded : sudoku16_xor_84_normalized_case 29 := by sorry
