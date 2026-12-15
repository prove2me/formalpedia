-- Prove2me | Theorems.hex_7e.hex_05.Thm_LangtonsAnt_belowChkS_sound
-- name    : LangtonsAnt.belowChkS_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.600748+00:00
-- url     : https://prove2.me/theorems/7e054b6b-b1a3-5c65-8846-b250986131b3
-- title:
--   Soundness of the below-seam half-strip check for scaled drifts
-- statement:
--   Let $a : \mathrm{SDrift}$ be a scaled drift (drift $a.d$ taken $a.p = a.m + 1$ periods at a time), $w : \mathrm{Drift}$, $r : \mathrm{Strip}$ a half-strip, and $s \in \mathbb{Z}$ a seam level. If `belowChkS a w r s = true`, then every cell in the half-strip $(w, r)$ lies strictly below seam $s$ with respect to the scaled leveling $a.\mathrm{lvl}$:
--
--   $$\mathrm{belowChkS}\; a\; w\; r\; s = \mathrm{true} \implies \forall z \in \mathbb{Z}^2,\; \mathrm{inStrip}\; w\; r\; z = \mathrm{true} \implies a.\mathrm{lvl}.\mathrm{lev}(z) < s.$$
--
--   This certifies the lower-side condition when placing a final highway certificate below a multi-period stretch seam.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.belowChkS_sound` in module `LangtonsAnt.Lanes` (lines 217–227).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L217-L227

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt

theorem LangtonsAnt.belowChkS_sound {a : SDrift} {w : Drift} {r : Strip} {s : Int} (h : belowChkS a w r s = true) :
    ∀ z, inStrip w r z = true → a.lvl.lev z < s := by sorry
