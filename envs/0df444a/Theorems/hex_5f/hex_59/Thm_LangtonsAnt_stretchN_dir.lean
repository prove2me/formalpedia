-- Prove2me | Theorems.hex_5f.hex_59.Thm_LangtonsAnt_stretchN_dir
-- name    : LangtonsAnt.stretchN_dir
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.684883+00:00
-- url     : https://prove2.me/theorems/5f59c956-83bb-52f4-9122-c3e5d54648f2
-- title:
--   Heading invariance under $n$-period seam stretching
-- statement:
--   For any leveling $L : \mathrm{Leveling}$, seam $s \in \mathbb{Z}$, stretch count $n \in \mathbb{N}$, and state $\sigma : \mathrm{State}$, $n$-fold seam stretching leaves the ant's heading unchanged:
--
--   $$(\mathrm{stretchN}(L, s, n, \sigma)).\mathrm{dir} = \sigma.\mathrm{dir}.$$
--
--   This supplies the heading component whenever constructing regional agreement (`Agree`) between base and stretched states.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 711–713).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L711-L713

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretchN_dir (L : Leveling) (s : Int) : ∀ (n : Nat) (σ : State), (stretchN L s n σ).dir = σ.dir := by sorry
