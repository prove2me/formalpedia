-- Prove2me | Theorems.hex_a1.hex_16.Thm_sudoku16_xor_84_normalized_weight_20_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_20_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:19.313407+00:00
-- url     : https://prove2.me/theorems/a116f350-66a3-558a-8790-85a77720e367
-- title:
--   84-clue XOR Sudoku case 18 — weight 20
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 18. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 6, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 18 of the finite classification. Its computational audit entry is `whole-20`, with 197,031 initial clauses and 583,194 independently replayed deductions. Input SHA-256 `4d7ad1a0027cc3c9fe2a5cbe0af66e405f6c1038356fb308ad86e7621b40c268`. Proof stream SHA-256 `2f6fb6cc4c65529b689adc05bb83e23d673781ba271d4cd0f0094183e9ed5420`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 18; audit.json, job whole-20.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_20_is_excluded : sudoku16_xor_84_normalized_case 18 := by sorry
