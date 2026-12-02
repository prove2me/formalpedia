-- Prove2me | Theorems.hex_ba.hex_ca.Thm_sudoku16_xor_84_restricted_opposite_weight_13_is_excluded
-- name    : sudoku16_xor_84_restricted_opposite_weight_13_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:33.44468+00:00
-- url     : https://prove2.me/theorems/bacab84d-8c95-56f7-ace0-980bb1d5d840
-- title:
--   84-clue XOR Sudoku case 61 — weight 13 with the remaining opposite-panel condition
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 61. The first panel partition has normalized weight 13. The opposite partition belongs to an orbit of stage at least one. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 61 of the finite classification. Its computational audit entry is `restricted-13`, with 205,224 initial clauses and 968,066 independently replayed deductions. Input SHA-256 `3dfaa56c02cbe685fc39a8b4644595425d13a74aa266dbcd6c12459ad9971c6f`. Proof stream SHA-256 `bac0ffad6f2152e7562d77e0a3527a33aa718c8e16ecc8d472b3c63aef3db497`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 61; audit.json, job restricted-13.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_restricted_opposite_weight_13_is_excluded : sudoku16_xor_84_normalized_case 61 := by sorry
