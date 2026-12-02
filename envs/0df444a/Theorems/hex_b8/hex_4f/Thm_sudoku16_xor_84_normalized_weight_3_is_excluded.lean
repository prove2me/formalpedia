-- Prove2me | Theorems.hex_b8.hex_4f.Thm_sudoku16_xor_84_normalized_weight_3_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_3_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:14.574991+00:00
-- url     : https://prove2.me/theorems/b84fb19f-474a-5dcf-b5f4-b043d79e2775
-- title:
--   84-clue XOR Sudoku case 3 — weight 3
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 3. The sixteen panel sizes, in normalized order, are 6, 6, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 3 of the finite classification. Its computational audit entry is `whole-3`, with 197,031 initial clauses and 893,304 independently replayed deductions. Input SHA-256 `af8d1de824dda8bc327e34a28769bcfbf42d33bbef62810ca8faaae6df2fede1`. Proof stream SHA-256 `d1f1800d1e3c3a097449e989bc183c552c1f299b20f0235f9c8da294aee301ce`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 3; audit.json, job whole-3.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_3_is_excluded : sudoku16_xor_84_normalized_case 3 := by sorry
