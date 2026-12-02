-- Prove2me | Theorems.hex_59.hex_36.Thm_sudoku16_xor_84_normalized_weight_43_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_43_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:27.110707+00:00
-- url     : https://prove2.me/theorems/59367de5-d0a1-5f83-97cd-cf5d0ebd4d80
-- title:
--   84-clue XOR Sudoku case 40 — weight 43
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 40. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 6, 5, 5, 5, 6, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 40 of the finite classification. Its computational audit entry is `whole-43`, with 197,035 initial clauses and 2,805,721 independently replayed deductions. Input SHA-256 `0afecb9c4576af5f9f5ab133cef69595c977503b03c0e77aaeebb7157cb1446b`. Proof stream SHA-256 `09850f86c619a1dd541b309c7b19ed784497db22484cfee722ae6db8372f98dd`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 40; audit.json, job whole-43.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_43_is_excluded : sudoku16_xor_84_normalized_case 40 := by sorry
