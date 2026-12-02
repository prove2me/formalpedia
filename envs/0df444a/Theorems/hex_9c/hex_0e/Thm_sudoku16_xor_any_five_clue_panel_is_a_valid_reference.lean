-- Prove2me | Theorems.hex_9c.hex_0e.Thm_sudoku16_xor_any_five_clue_panel_is_a_valid_reference
-- name    : sudoku16_xor_any_five_clue_panel_is_a_valid_reference
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:25:02.151412+00:00
-- url     : https://prove2.me/theorems/9c0eb821-3253-5797-8d57-b1b673975144
-- title:
--   Any five-clue panel can serve as the reference in the 84-clue XOR Sudoku search
-- statement:
--   Fix the numbers of clues in the sixteen panels of an 84-clue placement on the 16 × 16 XOR Sudoku grid. Choose any panel whose prescribed count is five. Ruling out counterexamples with the canonical five positions in this panel is equivalent to ruling them out in every placement with those counts. The same choice is available for each of the 64 weight patterns.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Global Xor84PublicCases.Xor84Hitting

theorem sudoku16_xor_any_five_clue_panel_is_a_valid_reference (c : Fin 64) (k : Pair) (free : (marks c).count k=0) :
  (∀ s : Finset Cell, s.card=84 → (∀ j : Pair, (selected s true j).card=5+(marks c).count j) → (∀ b d : Q, (k.1,b,d,k.2) ∈ s ↔ canonical.testBit (pairIndex (b,d))=true) → ¬Counterexample s) ↔
  (∀ s : Finset Cell, s.card=84 → (∀ j : Pair, (selected s true j).card=5+(marks c).count j) → ¬Counterexample s) := by sorry
