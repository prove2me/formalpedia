-- Prove2me | Theorems.hex_51.hex_12.Thm_sudoku16_xor_84_normalized_weight_41_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_41_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:26.888882+00:00
-- url     : https://prove2.me/theorems/5112d316-1e21-56a6-9bc9-0b4bfb80afa7
-- title:
--   84-clue XOR Sudoku case 38 — weight 41
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 38. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 38 of the finite classification. Its computational audit entry is `whole-41`, with 197,031 initial clauses and 4,533,859 independently replayed deductions. Input SHA-256 `248fe175e014cfa008d249387a24362b8041b6d413d38fc4cf0da61ad330c3e8`. Proof stream SHA-256 `94422b5b2d950937d83f498a48bef6001c8e79ce2f45e3df77ab37fe3c8d3a24`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 38; audit.json, job whole-41.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_41_is_excluded : sudoku16_xor_84_normalized_case 38 := by sorry
