-- Prove2me | Theorems.hex_84.hex_f0.Thm_sudoku16_xor_84_normalized_weight_39_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_39_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:26.309743+00:00
-- url     : https://prove2.me/theorems/84f08bd3-dbc2-5aa9-971e-3b617ef05adb
-- title:
--   84-clue XOR Sudoku case 37 — weight 39
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 37. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 6, 5, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 37 of the finite classification. Its computational audit entry is `whole-39`, with 198,467 initial clauses and 369,313 independently replayed deductions. Input SHA-256 `0695d6b44d3908f5d2a34f29015008fb3d76c54cea76b74674072a9f9726e706`. Proof stream SHA-256 `43b18324da1341d90532a9283386cdbbda1ccef43ebb6176eb868b8cab8967a1`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 37; audit.json, job whole-39.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_39_is_excluded : sudoku16_xor_84_normalized_case 37 := by sorry
