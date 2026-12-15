-- Prove2me | Theorems.hex_95.hex_b5.Thm_LangtonsAnt_run_col_of_not_visited
-- name    : LangtonsAnt.run_col_of_not_visited
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.281335+00:00
-- url     : https://prove2.me/theorems/95b5ecc3-b76b-562e-b47f-f0355ffab42e
-- title:
--   Color invariance of unvisited cells along a run
-- statement:
--   For any step count $k \in \mathbb{N}$, state $\sigma : \mathrm{State}$, and lattice cell $z \in \mathbb{Z}^2$, if the ant does not occupy $z$ at any step prior to $k$, i.e., $\forall i < k,\; (\mathrm{run}(i, \sigma)).\mathrm{pos} \ne z$, then the color of $z$ after $k$ steps equals its initial color:
--
--   $$(\mathrm{run}(k, \sigma)).\mathrm{col}(z) = \sigma.\mathrm{col}(z).$$
--
--   This basic persistence fact is used to show that cell colors outside the level range of a corridor crossing block remain unaltered.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 74–81).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L74-L81

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.run_col_of_not_visited :
    ∀ (k : Nat) (σ : State) (z : Cell), (∀ i, i < k → (run i σ).pos ≠ z) → (run k σ).col z = σ.col z := by sorry
