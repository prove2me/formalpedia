-- Prove2me | Theorems.hex_9e.hex_aa.Thm_sudoku16_xor_84_normalized_weight_8_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_8_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.588503+00:00
-- url     : https://prove2.me/theorems/9eaab10a-5a3b-53c8-90a7-65f7b7129452
-- title:
--   84-clue XOR Sudoku case 8 — weight 8
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 8. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 8 of the finite classification. Its computational audit entry is `whole-8`, with 197,031 initial clauses and 2,588,193 independently replayed deductions. Input SHA-256 `685134c1de28bccbe418c91234b7641553510d09ff4e6ec65e60bdd02cf99563`. Proof stream SHA-256 `7523d39a35e0d075d87d0d414d6b0fe63aabd32536c04fcaf6bcdd6dc6543c94`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 8; audit.json, job whole-8.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_8_is_excluded : sudoku16_xor_84_normalized_case 8 := by sorry
