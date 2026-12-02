-- Prove2me | Theorems.hex_89.hex_37.Thm_sudoku16_xor_84_normalized_weight_47_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_47_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:28.321326+00:00
-- url     : https://prove2.me/theorems/89378104-7870-519f-a1d3-2f1a6e10055e
-- title:
--   84-clue XOR Sudoku case 44 — weight 47
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 44. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 7, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 44 of the finite classification. Its computational audit entry is `whole-47`, with 198,469 initial clauses and 675,506 independently replayed deductions. Input SHA-256 `2776043f29587bd9f91554af29dd767548dadec7098667b4648d73fe376f9954`. Proof stream SHA-256 `95527932037809964a2161fb0c246ff1f0ac989a361bbed1fd3f138af6983668`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 44; audit.json, job whole-47.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_47_is_excluded : sudoku16_xor_84_normalized_case 44 := by sorry
