-- Prove2me | Theorems.hex_bd.hex_5f.Thm_LangtonsAnt_OnHighway_of_shift
-- name    : LangtonsAnt.OnHighway.of_shift
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:57.499654+00:00
-- url     : https://prove2.me/theorems/bd5f04c2-26e4-524c-8e43-c131961e6a7e
-- title:
--   Invariance of `OnHighway` under lattice translation
-- statement:
--   Let $\sigma$ be any state of Langton's ant on $\mathbb{Z}^2$ and let $v \in \mathbb{Z}^2$ be any translation vector. If the translated state $\mathrm{shift}\; v\; \sigma$ satisfies $\mathrm{OnHighway}\; (\mathrm{shift}\; v\; \sigma)$, then $\sigma$ satisfies $\mathrm{OnHighway}\; \sigma$:
--
--   $$\mathrm{OnHighway}\; (\mathrm{shift}\; v\; \sigma) \implies \mathrm{OnHighway}\; \sigma.$$
--
--   This translational symmetry allows any initial ant position on $\mathbb{Z}^2$ to be shifted to the origin $(0, 0)$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.OnHighway.of_shift` in module `LangtonsAnt.Symmetry` (lines 101–115).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Symmetry.lean#L101-L115

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
open LangtonsAnt

theorem LangtonsAnt.OnHighway.of_shift {σ : State} (v : Cell) (h : OnHighway (shift v σ)) : OnHighway σ := by sorry
