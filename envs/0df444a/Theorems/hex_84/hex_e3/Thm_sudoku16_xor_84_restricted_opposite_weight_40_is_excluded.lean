-- Prove2me | Theorems.hex_84.hex_e3.Thm_sudoku16_xor_84_restricted_opposite_weight_40_is_excluded
-- name    : sudoku16_xor_84_restricted_opposite_weight_40_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:33.816169+00:00
-- url     : https://prove2.me/theorems/84e3c303-630a-5638-b56c-0ad4c5bb1fc3
-- title:
--   84-clue XOR Sudoku case 62 — weight 40 with the remaining opposite-panel condition
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 62. The first panel partition has normalized weight 40. The opposite partition belongs to an orbit of stage at least one. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 62 of the finite classification. Its computational audit entry is `restricted-40`, with 205,224 initial clauses and 2,316,392 independently replayed deductions. Input SHA-256 `93b965466ac53c45798d827f1128f551aa006538e035f43782fe33268dd9a155`. Proof stream SHA-256 `879c5f969e43b722c3779d7370f4eac88d72ab9bfb49eb63e6278eeef0c68b77`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 62; audit.json, job restricted-40.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_restricted_opposite_weight_40_is_excluded : sudoku16_xor_84_normalized_case 62 := by sorry
