-- Prove2me | Theorems.hex_64.hex_ff.Thm_sudoku16_xor_84_normalized_weight_49_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_49_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:29.070156+00:00
-- url     : https://prove2.me/theorems/64ffbb45-f63c-5253-8e19-a1bfe8f4f914
-- title:
--   84-clue XOR Sudoku case 46 — weight 49
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 46. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 8, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 46 of the finite classification. Its computational audit entry is `whole-49`, with 201,151 initial clauses and 391,957 independently replayed deductions. Input SHA-256 `5f488beafb7188dd1f29a64e9952ac865051ff0cc1fca193c9f27ba48223a794`. Proof stream SHA-256 `46a9c01b18ab0af9ab934f5948a1e384efb55f01e3cd50bf5ff53ca175fdd0b1`. A complete Lean proof of this geometric statement closes the branch.
--
--   ### Existing formal results and proof sources
--
--   A complete local Lean proof of this exact indexed statement is available for transfer to Prove2Me. The archive contains its transitive Lean source dependencies, the pinned environment, and separate replay instructions for index 46 (weight 49). Run `lake env python check.py 46` from the extracted directory after fetching the pinned Mathlib cache. Archive SHA-256 `34652e3829a4d5f436b40fc7b4abe966dc63c596f9422406887ec70dbc750977`. [Download the Lean proof sources](https://github.com/gperdigao/xor-sudoku-85/releases/download/audit-v1/lean-families-36-and-49.zip)
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 46; audit.json, job whole-49.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_49_is_excluded : sudoku16_xor_84_normalized_case 46 := by sorry
