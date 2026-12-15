-- Prove2me | Theorems.hex_82.hex_2b.Thm_LangtonsAnt_addAt_length
-- name    : LangtonsAnt.addAt_length
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:27.62261+00:00
-- url     : https://prove2.me/theorems/822b7047-e8a8-523a-8040-1490e7a81a02
-- title:
--   Length preservation of indexed vector addition
-- statement:
--   For every displacement vector $v \in \mathbb{Z}^2$, index $j \in \mathbb{N}$, and vector list $l : \mathrm{List}\; \mathrm{Cell}$, adding $v$ to entry $j$ of $l$ via `addAt v j l` preserves the list length:
--
--   $$(\mathrm{addAt}\; v\; j\; l).\mathrm{length} = l.\mathrm{length}.$$
--
--   This invariant ensures that building the parameter-vector list `lvec k us cs z` of a line preserves its length $k$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.addAt_length` in module `LangtonsAnt.CoverBox` (lines 233–239).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L233-L239

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.addAt_length (v : Cell) : ∀ (j : Nat) (l : List Cell), (addAt v j l).length = l.length := by sorry
