-- Prove2me | Theorems.hex_6e.hex_54.Thm_sudoku16_xor_84_normalized_weight_25_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_25_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:20.196528+00:00
-- url     : https://prove2.me/theorems/6e545ac6-f914-5a3b-8082-b044b78cf964
-- title:
--   84-clue XOR Sudoku case 23 — weight 25
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 23. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 23 of the finite classification. Its computational audit entry is `whole-25`, with 197,035 initial clauses and 2,170,778 independently replayed deductions. Input SHA-256 `e134f5f4c0b3544a8c0118a134cf1bc980fcbed1bdd90affdccbe160d6800683`. Proof stream SHA-256 `5055d3a6fc462722e3c3ebf128c227b3ff3423f92e3343dd59689880401a077f`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 23; audit.json, job whole-25.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_25_is_excluded : sudoku16_xor_84_normalized_case 23 := by sorry
