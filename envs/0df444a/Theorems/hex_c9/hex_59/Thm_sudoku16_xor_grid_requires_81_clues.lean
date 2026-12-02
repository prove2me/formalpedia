-- Prove2me | Theorems.hex_c9.hex_59.Thm_sudoku16_xor_grid_requires_81_clues
-- name    : sudoku16_xor_grid_requires_81_clues
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T14:16:26.836743+00:00
-- url     : https://prove2.me/theorems/c95955ea-4853-5294-9523-0b5f1ca7d320
-- title:
--   An explicit 16-by-16 Sudoku grid requires at least 81 clues
-- statement:
--   There is an explicit completed $16\times16$ Sudoku grid for which every choice of at most 80 clues is consistent with at least two valid completions.
--
--   Write a row as $(a,b)$ and a column as $(c,d)$, with each coordinate in $\{0,1,2,3\}$. A box is specified by $(a,c)$. Represent the 16 symbols as pairs from the same four-element set. Place the symbol $(a\mathbin{\oplus} d,b\mathbin{\oplus} c)$ in this cell, where $\oplus$ denotes bitwise exclusive-or. Then every row, column and box contains every symbol exactly once. For every set $S$ of cells of this grid,
--   $$
--   |S|\le 80 \quad\Longrightarrow\quad
--   \text{a different valid completion agrees with the grid on all of } S.
--   $$
--   This gives a lower bound of 81 clues for specifying this particular grid uniquely. Eppstein and Zhang established the lower bound of 80 via a packing of Latin squares in Section 4 of *Sudoku Grids That Require Many Clues*.
-- source:
--   David Eppstein and Xinyu Zhang, Sudoku Grids That Require Many Clues, Section 4 (80-clue construction). https://arxiv.org/abs/2607.05728

import Mathlib.Data.Finset.Card

theorem sudoku16_xor_grid_requires_81_clues :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧ ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 80 →
      ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by sorry
