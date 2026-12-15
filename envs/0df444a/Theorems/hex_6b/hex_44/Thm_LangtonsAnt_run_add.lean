-- Prove2me | Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
-- name    : LangtonsAnt.run_add
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:35.007547+00:00
-- url     : https://prove2.me/theorems/6b4400d6-4783-5363-ba17-0276c9de373b
-- title:
--   Additivity of multi-step runs for Langton's ant
-- statement:
--   For any non-negative integers $m, n \in \mathbb{N}$ and any state $s : \mathrm{State}$ of Langton's ant (a coloring $s.\mathrm{col} : \mathbb{Z}^2 \to \mathrm{Bool}$, position $s.\mathrm{pos} \in \mathbb{Z}^2$, and cardinal heading $s.\mathrm{dir} \in \{\mathrm{N}, \mathrm{E}, \mathrm{S}, \mathrm{W}\}$), executing $m + n$ steps from $s$ agrees with executing $m$ steps followed by $n$ steps:
--
--   $$\mathrm{run}(m + n, s) = \mathrm{run}(n, \mathrm{run}(m, s)).$$
--
--   This semigroup identity lets trajectory segments be split and concatenated across all highway, bitmask-simulation, and corridor-insertion arguments.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Basic` (lines 28–33).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Basic.lean#L28-L33

import Definitions.hex_77.hex_a7.Def_LangtonsAnt_Basic
open LangtonsAnt

theorem LangtonsAnt.run_add (m n : Nat) (s : State) : run (m + n) s = run n (run m s) := by sorry
