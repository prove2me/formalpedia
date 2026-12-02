-- Prove2me | Theorems.hex_9a.hex_32.Thm_sudoku16_xor_grid_requires_83_clues
-- name    : sudoku16_xor_grid_requires_83_clues
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T16:58:56.490234+00:00
-- url     : https://prove2.me/theorems/9a320bbc-3182-5c87-a29b-c10daaf6c332
-- title:
--   Even 82 clues leave an alternative on the explicit 16-by-16 XOR Sudoku grid
-- statement:
--   For the completed 16-by-16 Sudoku whose entry in row $(a,b)$ and column $(c,d)$ is $(a\oplus d,b\oplus c)$, every choice of at most 82 revealed cells admits a second valid completion. At least 83 clues are needed to determine this specific grid.
--
--   The fifteen-panel obstruction forces any hypothetical defining set of 82 clues to have exactly two six-clue panels and fourteen five-clue panels in each of two partitions. Four exceptional-pair types on each side and transposition give ten symmetry cases. A finite-domain checker excludes all ten cases, using the exact local compatibility of four ordinary panels. A separate SAT encoding yields 264 refutations with a total of 14,180,975 independently replayed RUP additions. This records the computational result; a Lean proof of this bound is a separate verification step.
-- source:
--   Strengthens the bound for this grid at https://prove2.me/theorems/7c20469e-4960-51aa-9261-65af5041cace

import Mathlib.Data.Finset.Card

theorem sudoku16_xor_grid_requires_83_clues :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧ ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 82 →
      ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by sorry
