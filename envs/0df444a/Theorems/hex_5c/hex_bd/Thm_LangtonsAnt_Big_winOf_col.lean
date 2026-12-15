-- Prove2me | Theorems.hex_5c.hex_bd.Thm_LangtonsAnt_Big_winOf_col
-- name    : LangtonsAnt.Big.winOf_col
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:12.078709+00:00
-- url     : https://prove2.me/theorems/5cbd0046-09ea-5312-aa95-4687ed6b1196
-- title:
--   Coloring equivalence between a hash-set state and its $1024 \times 1024$ byte window
-- statement:
--   Let $o : \mathrm{Cell}$ and $c : \mathrm{CSt}$. If the $1024 \times 1024$ byte window $\mathrm{Big.winOf}\;o\;c$ is nonempty ($(\mathrm{Big.winOf}\;o\;c).\mathrm{size} \ne 0$), then for every cell $z : \mathrm{Cell}$,
--
--   $$\mathrm{Big.wcol}\;o\;(\mathrm{Big.winOf}\;o\;c)\;z = c.\mathrm{black.contains}\;z.$$
--
--   This validates materializing a hash-set state into a $1024 \times 1024$ byte array prior to large-window search or near-contact walks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 701–713).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L701-L713

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.winOf_col {o : Cell} {c : CSt} (hs : (winOf o c).size ≠ 0) (z : Cell) :
    wcol o (winOf o c) z = c.black.contains z := by sorry
