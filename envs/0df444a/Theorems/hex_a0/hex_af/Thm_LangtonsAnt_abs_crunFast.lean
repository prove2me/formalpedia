-- Prove2me | Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
-- name    : LangtonsAnt.abs_crunFast
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.26364+00:00
-- url     : https://prove2.me/theorems/a0af2e31-28e1-5348-88be-af5cf3d8050e
-- title:
--   Multi-step simulation soundness of the fast unlogged executable simulator
-- statement:
--   For every step count $n \in \mathbb{N}$ and every computable state $c : \mathrm{CSt}$, running the fast unlogged simulator `crunFast n c` abstracts to the $n$-step abstract run `run n c.abs`:
--
--   $$(\mathrm{crunFast}_n(c)).\mathrm{abs} = \mathrm{run}_n(c.\mathrm{abs}).$$
--
--   This justifies using `crunFast` to advance states rapidly to certificate blocks without logging positions.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.abs_crunFast` in `LangtonsAnt.Checker` (lines 88–92).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L88-L92

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.abs_crunFast : ∀ (n : Nat) (c : CSt), (crunFast n c).abs = run n c.abs := by sorry
