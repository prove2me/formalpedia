-- Prove2me | Theorems.hex_7c.hex_20.Thm_sudoku16_xor_grid_requires_82_clues
-- name    : sudoku16_xor_grid_requires_82_clues
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T15:54:22.806172+00:00
-- url     : https://prove2.me/theorems/7c20469e-4960-51aa-9261-65af5041cace
-- title:
--   Even 81 clues cannot determine this explicit 16-by-16 Sudoku grid
-- statement:
--   Take the explicit completed 16-by-16 Sudoku whose entry in row $(a,b)$ and column $(c,d)$ is the symbol $(a\mathbin{\oplus} d,b\mathbin{\oplus} c)$, with all four coordinates in $\{0,1,2,3\}$ and the box specified by $(a,c)$. For every choice of at most 81 revealed entries, another valid completion agrees with all of them. Thus this grid requires at least 82 clues to specify uniquely.
--
--   The computational proof checks every case, using alternative completions on Latin panels, two-symbol switches, and embedded 4-by-4 Sudoku boards. With 81 clues, each of two partitions has fifteen panels containing five clues and one containing six. Grid symmetries place the first exceptional panel at the origin and a neighbouring ordinary panel in canonical form. The other exceptional panel has sixteen possible positions. Each resulting Boolean constraint system is inconsistent. Sixteen LRAT certificates contain 723,325 independently replayed reverse-unit-propagation steps in total. This does not fix the exact minimum.
-- source:
--   Strengthens the certified 81-clue lower bound for the same grid: https://prove2.me/theorems/c95955ea-4853-5294-9523-0b5f1ca7d320

import Mathlib.Data.Finset.Card

theorem sudoku16_xor_grid_requires_82_clues :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧ ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 81 →
      ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by sorry
