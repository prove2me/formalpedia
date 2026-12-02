-- Prove2me | Theorems.hex_a5.hex_c0.Thm_sudoku16_xor_84_normalized_weight_26_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_26_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:21.654349+00:00
-- url     : https://prove2.me/theorems/a5c0211f-a6f7-58be-9c1f-e9d7886dbdf6
-- title:
--   84-clue XOR Sudoku case 24 — weight 26
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 24. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 6, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 24 of the finite classification. Its computational audit entry is `whole-26`, with 197,031 initial clauses and 2,413,626 independently replayed deductions. Input SHA-256 `c3c61039ec119836ea71d81185376d3631d3482b43b24084c0024c954082eda9`. Proof stream SHA-256 `b7fce6ea335bbd8cf0e1a9d22e5e3b5b32be2b74233334f69f04de8193b0bc84`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 24; audit.json, job whole-26.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_26_is_excluded : sudoku16_xor_84_normalized_case 24 := by sorry
