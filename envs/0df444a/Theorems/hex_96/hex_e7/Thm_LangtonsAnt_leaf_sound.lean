-- Prove2me | Theorems.hex_96.hex_e7.Thm_LangtonsAnt_leaf_sound
-- name    : LangtonsAnt.leaf_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.465883+00:00
-- url     : https://prove2.me/theorems/96e7cb8f-41b2-58f4-bb14-df24444f0c0e
-- title:
--   Soundness of a line leaf in a parametric box covering
-- statement:
--   Let $k \in \mathbb{N}$, $B : \mathrm{Box}$, $l : \mathrm{Line}$ be a stack-checker line (`CERT`, `CERTQ`, or `CERTP`), and $\mathrm{us} : \mathrm{List}\; \mathrm{Use}$. Suppose `leafFits k B l us = true` (every stretch of $l$ maps to a parameter index $< k$ and $B$ has the same entries as `lineBox k us (specs0 0 l.ds) l.cells`) and `l.ok = true` (the stack checker accepts $l$). Then every member $\nu : \mathbb{N} \to \mathbb{N}$ of box $B$ reaches a highway:
--
--   $$\mathrm{leafFits}\; k\; B\; l\; \mathrm{us} = \mathrm{true} \;\land\; l.\mathrm{ok} = \mathrm{true} \implies \forall \nu : \mathbb{N} \to \mathbb{N},\; \mathrm{Good}\; (\mathrm{boxAt}\; B\; \nu).$$
--
--   This validates parametric line leaves (`tag = 1`) in box-covering trees without trusting external certificate parsing.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.leaf_sound` in module `LangtonsAnt.CoverBox` (lines 417–426).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L417-L426

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.leaf_sound {k : Nat} {B : Box} {l : Line} {us : List Use} (h : leafFits k B l us = true)
    (hl : l.ok = true) (ν : Nat → Nat) : Good (boxAt B ν) := by sorry
