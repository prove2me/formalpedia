-- Prove2me | Theorems.hex_4c.hex_d1.Thm_sudoku16_xor_84_weight_case_59_physical_sources_4096_6143
-- name    : sudoku16_xor_84_weight_case_59_physical_sources_4096_6143
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:44:14.342174+00:00
-- url     : https://prove2.me/theorems/4cd1205f-d1c5-5306-b53a-ff3442ad99bd
-- title:
--   Physical sources of 84-clue XOR Sudoku constraints 4096 through 6143 in weight case 59
-- statement:
--   Each of these 2,048 constraints has a checked explanation in the cells and panel weights of the 16 × 16 XOR Sudoku grid. The interval covers original constraint indices 4,096 through 6,143 in normalized weight case 59.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied

theorem sudoku16_xor_84_weight_case_59_physical_sources_4096_6143 (j : Nat) (low : 4096≤j) (high : j<6144) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by sorry
