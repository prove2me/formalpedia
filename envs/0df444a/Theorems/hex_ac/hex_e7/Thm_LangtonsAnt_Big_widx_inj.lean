-- Prove2me | Theorems.hex_ac.hex_e7.Thm_LangtonsAnt_Big_widx_inj
-- name    : LangtonsAnt.Big.widx_inj
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:59.128414+00:00
-- url     : https://prove2.me/theorems/ace7336a-9788-59c3-b845-0d6c1ac0f575
-- title:
--   Injectivity of cell indexing in the $1024 \times 1024$ byte window
-- statement:
--   Let $o, z, p : \mathrm{Cell}$ and $i, j \in \mathbb{N}$. If $z$ and $p$ lie in the $1024 \times 1024$ window (`LangtonsAnt.Big.widx`) anchored at corner $o$ with $\mathrm{widx}\;o\;z = \mathrm{some}\;j$ and $\mathrm{widx}\;o\;p = \mathrm{some}\;i$, then
--
--   $$i = j \iff z = p.$$
--
--   This establishes injectivity of the row-major byte encoding for the enlarged $1024 \times 1024$ window used on long three-black-cell excursions.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 46–65).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L46-L65

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.widx_inj {o z p : Cell} {i j : Nat} (hz : widx o z = some j) (hp : widx o p = some i) :
    i = j ↔ z = p := by sorry
