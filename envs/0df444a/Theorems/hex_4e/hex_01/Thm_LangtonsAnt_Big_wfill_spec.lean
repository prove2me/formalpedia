-- Prove2me | Theorems.hex_4e.hex_01.Thm_LangtonsAnt_Big_wfill_spec
-- name    : LangtonsAnt.Big.wfill_spec
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:59.437814+00:00
-- url     : https://prove2.me/theorems/4e01bb0a-0898-52ca-a0c0-47ee575850df
-- title:
--   Coloring specification for batch cell insertion into the $1024 \times 1024$ window
-- statement:
--   Let $o : \mathrm{Cell}$ be a window corner. For every cell list $l : \mathrm{List}\;\mathrm{Cell}$ and byte array $g : \mathrm{ByteArray}$, if $(l.\mathrm{foldl}\;(\mathrm{Big.wfill1}\;o)\;g).\mathrm{size} \ne 0$, then for every cell $z : \mathrm{Cell}$,
--
--   $$\mathrm{Big.wcol}\;o\;(l.\mathrm{foldl}\;(\mathrm{Big.wfill1}\;o)\;g)\;z = (\mathrm{Big.wcol}\;o\;g\;z \mathbin{||} \mathrm{decide}\;(z \in l)).$$
--
--   This specifies the coloring produced by inserting a finite list of black cells into a $1024 \times 1024$ byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 652–685).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L652-L685

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wfill_spec (o : Cell) : ∀ (l : List Cell) (g : ByteArray), (l.foldl (wfill1 o) g).size ≠ 0 →
    ∀ z, wcol o (l.foldl (wfill1 o) g) z = (wcol o g z || decide (z ∈ l)) := by sorry
