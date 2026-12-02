-- Prove2me | Theorems.hex_5e.hex_d4.Thm_sudoku16_xor_84_weight_case_59_physical_sources_12288_14335
-- name    : sudoku16_xor_84_weight_case_59_physical_sources_12288_14335
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:52:52.50957+00:00
-- url     : https://prove2.me/theorems/5ed403ed-08f4-513e-b3e7-c342b2ecae6a
-- title:
--   Physical sources of 84-clue XOR Sudoku constraints 12288 through 14335 in weight case 59
-- statement:
--   Each of these 2,048 constraints has a checked explanation in the cells and panel weights of the 16 × 16 XOR Sudoku grid. The interval covers original constraint indices 12,288 through 14,335 in normalized weight case 59.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied

theorem sudoku16_xor_84_weight_case_59_physical_sources_12288_14335 (j : Nat) (low : 12288≤j) (high : j<14336) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by sorry
