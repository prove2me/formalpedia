-- Prove2me | Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
-- name    : LangtonsAnt.crun_snd
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.039577+00:00
-- url     : https://prove2.me/theorems/97c0d314-9d62-5b13-8a53-01bc94c7e022
-- title:
--   Trajectory-list soundness of the position-logging executable simulator
-- statement:
--   For every step count $n \in \mathbb{N}$ and every computable state $c : \mathrm{CSt}$, the list of visited cells `(crun n c).2` recorded during the first $n$ executable steps equals the abstract position list `posList n c.abs`:
--
--   $$(\mathrm{crun}_n(c)).2 = \mathrm{posList}_n(c.\mathrm{abs}).$$
--
--   This certifies that finite checks over the recorded position list reflect the actual trajectory of `c.abs`.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.crun_snd` in `LangtonsAnt.Checker` (lines 113–118).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L113-L118

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.crun_snd : ∀ (n : Nat) (c : CSt), (crun n c).2 = posList n c.abs := by sorry
