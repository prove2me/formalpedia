-- Prove2me | Theorems.hex_7a.hex_6a.Thm_LangtonsAnt_highway_from_blank_grid
-- name    : LangtonsAnt.highway_from_blank_grid
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:39.24458+00:00
-- url     : https://prove2.me/theorems/7a6a90a1-aca5-5a6d-94ea-71050d78a226
-- title:
--   Periodic highway motion from the blank grid from step $9{,}976$
-- statement:
--   Starting from the blank grid `blank` (every cell white, ant at $(0, 0)$ heading north), for every step number $n \in \mathbb{N}$ satisfying $9976 \le n$, the ant's position $104$ steps later is shifted by $(-2, -2)$:
--
--   $$\forall n \ge 9976, \quad (\mathrm{run}(n + 104, \mathrm{blank})).\mathrm{pos} = (\mathrm{run}(n, \mathrm{blank})).\mathrm{pos} + (-2, -2).$$
--
--   This establishes the eternal period-$104$ diagonal highway of classical Langton's ant from the blank grid, providing the forward half of `blank_grid_highway`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.BlankGrid` (lines 58–112).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/BlankGrid.lean#L58-L112

import Definitions.hex_4a.hex_6e.Def_LangtonsAnt_BlankGrid
open LangtonsAnt

theorem LangtonsAnt.highway_from_blank_grid (n : Nat) (hn : 9976 ≤ n) :
    (run (n + 104) blank).pos = (run n blank).pos + ⟨-2, -2⟩ := by sorry
