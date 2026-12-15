-- Prove2me | Theorems.hex_b8.hex_d3.Thm_LangtonsAnt_wfill_spec
-- name    : LangtonsAnt.wfill_spec
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:55.211797+00:00
-- url     : https://prove2.me/theorems/b8d3c698-5114-571a-8aae-eea72451fe4f
-- title:
--   Coloring specification for batch cell insertion into the $512 \times 512$ window
-- statement:
--   Let $o : \mathrm{Cell}$ be a window corner. For every cell list $l : \mathrm{List}\;\mathrm{Cell}$ and byte array $g : \mathrm{ByteArray}$, if folding $\mathrm{wfill1}\;o$ over $l$ yields a nonempty array ($(l.\mathrm{foldl}\;(\mathrm{wfill1}\;o)\;g).\mathrm{size} \ne 0$), then for every cell $z : \mathrm{Cell}$,
--
--   $$\mathrm{wcol}\;o\;(l.\mathrm{foldl}\;(\mathrm{wfill1}\;o)\;g)\;z = (\mathrm{wcol}\;o\;g\;z \mathbin{||} \mathrm{decide}\;(z \in l)).$$
--
--   This characterizes the grid coloring after loading a finite list of black cells into a $512 \times 512$ byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 791–824).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L791-L824

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wfill_spec (o : Cell) : ∀ (l : List Cell) (g : ByteArray), (l.foldl (wfill1 o) g).size ≠ 0 →
    ∀ z, wcol o (l.foldl (wfill1 o) g) z = (wcol o g z || decide (z ∈ l)) := by sorry
