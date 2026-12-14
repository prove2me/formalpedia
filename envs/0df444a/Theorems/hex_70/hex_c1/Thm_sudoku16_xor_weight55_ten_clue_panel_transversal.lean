-- Prove2me | Theorems.hex_70.hex_c1.Thm_sudoku16_xor_weight55_ten_clue_panel_transversal
-- name    : sudoku16_xor_weight55_ten_clue_panel_transversal
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:33:48.962714+00:00
-- url     : https://prove2.me/theorems/70c1a09a-d6d0-51f2-b608-419ab51237a9
-- title:
--   An 86-cell transversal with ten clues in the weight-55 heavy panel
-- statement:
--   In the exterior profile of weight 55, retain the canonical five-cell anchor and put six cells in panel $(0,0)$ and five in every other exterior panel. There is a board with ten cells in the heavy panel $(1,1)$ which hits all 1,504 short changes. It contains 86 cells in total.
-- source:
--   Constructive upper-bound witness for the weight-55 case of the XOR Sudoku mission, https://prove2.me/theorems/1f924c0d-68e3-5dc0-94ba-bd58e2b9ecea .

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel

theorem sudoku16_xor_weight55_ten_clue_panel_transversal :
    ∃ s : Finset Cell, s.card = 86 ∧ Hits s ∧
      (∀ k : Pair, (selected s true k).card =
        if k = (1, 1) then 10 else if k = (0, 0) then 6 else 5) ∧
      (∀ j : Pair, j ∈ selected s true (0, 2) ↔ canonical.testBit (pairIndex j) = true) := by sorry
