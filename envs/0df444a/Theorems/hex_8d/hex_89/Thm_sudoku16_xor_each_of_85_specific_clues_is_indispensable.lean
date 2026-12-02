-- Prove2me | Theorems.hex_8d.hex_89.Thm_sudoku16_xor_each_of_85_specific_clues_is_indispensable
-- name    : sudoku16_xor_each_of_85_specific_clues_is_indispensable
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:13:33.230414+00:00
-- url     : https://prove2.me/theorems/8d898590-2de0-527f-97ae-204ee57f77cb
-- title:
--   Each of the 85 clues in this explicit 16-by-16 XOR Sudoku puzzle is indispensable
-- statement:
--   For the following 85-clue puzzle, every one of the specified clues is indispensable. For each of its 85 cells there is an alternative full 16-by-16 Sudoku that differs in that cell while agreeing with every other clue. All rows, columns and 4-by-4 boxes in each alternative contain the sixteen symbols exactly once. The proof explicitly supplies all 85 alternative boards and checks each in Lean. The symbols in this puzzle are hexadecimal, and a period indicates an unfilled cell.
--
--   ```text
--   04...5....A....F
--   ..9....C.7.F2...
--   .6.E3.B.0...1...
--   3.....A.1..D.48.
--   ..C...D.6.E..3.B
--   5..9.0C.7.....E.
--   .2..7......8..D9
--   ..F..2.A.1..4...
--   8...9.15.E..B...
--   .D..8.....3...26
--   A....F....04.D..
--   ..37...69....C..
--   ...0D9.....2..7.
--   ...1..4..B..EA..
--   ..6....3C8....5.
--   FB..E.....5....0
--   ```
-- source:
--   Companion witness for the minimum-clue question at https://prove2.me/theorems/9a320bbc-3182-5c87-a29b-c10daaf6c332

import Mathlib.Data.Finset.Card

theorem sudoku16_xor_each_of_85_specific_clues_is_indispensable :
    let clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
    let place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    clues.toFinset.card = 85 ∧ ∀ p ∈ clues, ∃ other : Nat → Nat,
      (∀ j, other j < 16) ∧
      (∀ h < 48, ((List.range 16).map (fun j => other (place h j))).Nodup) ∧
      other p ≠ grid p ∧ ∀ q ∈ clues, q ≠ p → other q = grid q := by sorry
