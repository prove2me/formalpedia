-- Prove2me | Theorems.hex_d5.hex_13.Thm_LangtonsAnt_wcol_set
-- name    : LangtonsAnt.wcol_set
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.528395+00:00
-- url     : https://prove2.me/theorems/d513aefb-17c8-578b-bbe5-2f97b449707a
-- title:
--   Color-update law for byte writes in the $512 \times 512$ window
-- statement:
--   Let $o, p, z : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $i \in \mathbb{N}$ with $\mathrm{widx}\;o\;p = \mathrm{some}\;i$ and $h : i < g.\mathrm{size}$, and $v : \mathrm{UInt8}$. Writing byte $v$ at offset $i$ updates the decoded cell coloring $\mathrm{wcol}$ only at $p$:
--
--   $$\mathrm{wcol}\;o\;(g.\mathrm{set}\;i\;v\;h)\;z = \mathrm{if}\; z = p \;\mathrm{then}\; (v \ne 0) \;\mathrm{else}\; \mathrm{wcol}\;o\;g\;z.$$
--
--   This characterizes single-cell color updates in the $512 \times 512$ byte-array simulator and window initialization routines.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 85–106).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L85-L106

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wcol_set (o : Cell) (g : ByteArray) (p : Cell) (i : Nat) (hi : widx o p = some i) (h : i < g.size)
    (v : UInt8) (z : Cell) : wcol o (g.set i v h) z = if z = p then (v != 0) else wcol o g z := by sorry
