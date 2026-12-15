-- Prove2me | Theorems.hex_d2.hex_37.Thm_LangtonsAnt_Big_wstep_black
-- name    : LangtonsAnt.Big.wstep_black
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:58.375547+00:00
-- url     : https://prove2.me/theorems/d237176a-c369-5c30-be6a-8e2b537778d0
-- title:
--   Black-cell transition soundness in the $1024 \times 1024$ byte window
-- statement:
--   Let $o, p : \mathrm{Cell}$, $g : \mathrm{ByteArray}$, $d : \mathrm{Dir}$, and $i \in \mathbb{N}$ with $\mathrm{Big.widx}\;o\;p = \mathrm{some}\;i$, $h : i < g.\mathrm{size}$, and $(g[i] \ne 0) = \mathrm{true}$. Clearing byte $i$ to $0$, turning left to $d.\mathrm{left}$, and stepping forward abstracts to one Langton's ant step:
--
--   $$\mathrm{Big.wabs}\;o\;(g.\mathrm{set}\;i\;0\;h)\;(p + d.\mathrm{left.vec})\;d.\mathrm{left} = \mathrm{step}\;(\mathrm{Big.wabs}\;o\;g\;p\;d).$$
--
--   This verifies the black-cell case of single-step simulation in the $1024 \times 1024$ byte-array window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 103–125).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L103-L125

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wstep_black (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) (i : Nat) (hi : widx o p = some i)
    (h : i < g.size) (hb : (g[i] != 0) = true) :
    wabs o (g.set i 0 h) (p + d.left.vec) d.left = step (wabs o g p d) := by sorry
