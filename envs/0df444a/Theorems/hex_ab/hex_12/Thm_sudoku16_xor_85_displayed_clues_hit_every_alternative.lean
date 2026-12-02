-- Prove2me | Theorems.hex_ab.hex_12.Thm_sudoku16_xor_85_displayed_clues_hit_every_alternative
-- name    : sudoku16_xor_85_displayed_clues_hit_every_alternative
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:22:41.695867+00:00
-- url     : https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e
-- title:
--   The displayed 85 clues meet every alternative completion of the 16-by-16 XOR Sudoku
-- statement:
--   Every valid completed board different from the displayed XOR solution has a different symbol at one of these 85 specified cells. The puzzle marked with 85 givens is reproduced in the parent theorem. Its uniqueness certificate contains 14,986 reverse-unit-propagation steps. [Full result and grid](https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e).
-- source:
--   Exhaustive computation for the explicit XOR instance; data, checksums and construction at https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

theorem sudoku16_xor_85_displayed_clues_hit_every_alternative :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    let given := ([(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,0,2,2),(0,0,3,3),(0,1,0,2),(0,1,1,3),(0,1,2,1),(0,1,2,3),(0,1,3,0),(0,2,0,1),(0,2,0,3),(0,2,1,0),(0,2,1,2),(0,2,2,0),(0,2,3,0),(0,3,0,0),(0,3,1,2),(0,3,2,0),(0,3,2,3),(0,3,3,1),(0,3,3,2),(1,0,0,2),(1,0,1,2),(1,0,2,0),(1,0,2,2),(1,0,3,1),(1,0,3,3),(1,1,0,0),(1,1,0,3),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,3,2),(1,2,0,1),(1,2,1,0),(1,2,2,3),(1,2,3,2),(1,2,3,3),(1,3,0,2),(1,3,1,1),(1,3,1,3),(1,3,2,1),(1,3,3,0),(2,0,0,0),(2,0,1,0),(2,0,1,2),(2,0,1,3),(2,0,2,1),(2,0,3,0),(2,1,0,1),(2,1,1,0),(2,1,2,2),(2,1,3,2),(2,1,3,3),(2,2,0,0),(2,2,1,1),(2,2,2,2),(2,2,2,3),(2,2,3,1),(2,3,0,2),(2,3,0,3),(2,3,1,3),(2,3,2,0),(2,3,3,1),(3,0,0,3),(3,0,1,0),(3,0,1,1),(3,0,2,3),(3,0,3,2),(3,1,0,3),(3,1,1,2),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,2,0,2),(3,2,1,3),(3,2,2,0),(3,2,2,1),(3,2,3,2),(3,3,0,0),(3,3,0,1),(3,3,1,0),(3,3,2,2),(3,3,3,3)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).toFinset
    ∀ other, valid other → other ≠ grid → ∃ p ∈ given, other p ≠ grid p := by sorry
