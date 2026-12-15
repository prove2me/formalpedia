-- Prove2me | Theorems.hex_5b.hex_d9.Thm_LangtonsAnt_two_cells_reduction
-- name    : LangtonsAnt.two_cells_reduction
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.513206+00:00
-- url     : https://prove2.me/theorems/5bd908db-19ed-5ba7-9cc8-e2ada1c0bc1e
-- title:
--   First-contact reduction of two-black-cell configurations to ordered pairs
-- statement:
--   Let `Good l` mean that `ofCells l` reaches some diagonal highway, and let `bpos t` be the ant position at step $t$ on the blank grid `ofCells []`. Suppose:
--
--   1. `Good []` (the blank grid reaches a highway); and
--   2. for every cell $a$ and time $t_a$ such that `bpos ta = a` and `bpos t ≠ a` for all $t < t_a$ (i.e., $t_a$ is the blank-grid ant's first visit to $a$), `Good [a]` holds and, for every $t \ge t_a$ and every cell $b \neq a$ visited by `run t (ofCells [a])`, `Good [a, b]` holds.
--
--   Then `Good [a, b]` holds for every pair of distinct cells $a \neq b \in \mathbb{Z}^2$. This formalizes the Section 6.1 reduction of all two-black-cell configurations (from the origin facing north) to blank-grid first-contact pairs.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.two_cells_reduction` in `LangtonsAnt.Reduce` (lines 63–105).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Reduce.lean#L63-L105

import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce
open LangtonsAnt

theorem LangtonsAnt.two_cells_reduction
    (hblank : Good [])
    (hfirst : ∀ a ta, bpos ta = a → (∀ t, t < ta → bpos t ≠ a) →
      Good [a] ∧ ∀ t, ta ≤ t → ∀ b, (run t (ofCells [a])).pos = b → b ≠ a → Good [a, b])
    (a b : Cell) (hab : a ≠ b) : Good [a, b] := by sorry
