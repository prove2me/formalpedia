-- Prove2me | Theorems.hex_a1.hex_aa.Thm_LangtonsAnt_aboveChkS_sound
-- name    : LangtonsAnt.aboveChkS_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.561632+00:00
-- url     : https://prove2.me/theorems/a1aaf5e7-958f-5bb9-bdd8-91eaf3081b50
-- title:
--   Soundness of the above-seam half-strip check for scaled drifts
-- statement:
--   Let $a : \mathrm{SDrift}$ be a scaled drift, $w : \mathrm{Drift}$, $r : \mathrm{Strip}$ a half-strip, and $s \in \mathbb{Z}$ a seam level. If `aboveChkS a w r s = true`, then every cell in the half-strip $(w, r)$ lies at or above seam $s$ with respect to the scaled leveling $a.\mathrm{lvl}$:
--
--   $$\mathrm{aboveChkS}\; a\; w\; r\; s = \mathrm{true} \implies \forall z \in \mathbb{Z}^2,\; \mathrm{inStrip}\; w\; r\; z = \mathrm{true} \implies s \le a.\mathrm{lvl}.\mathrm{lev}(z).$$
--
--   This certifies the upper-side condition when placing a final highway certificate at or above a multi-period stretch seam.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.aboveChkS_sound` in module `LangtonsAnt.Lanes` (lines 229–239).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L229-L239

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt

theorem LangtonsAnt.aboveChkS_sound {a : SDrift} {w : Drift} {r : Strip} {s : Int} (h : aboveChkS a w r s = true) :
    ∀ z, inStrip w r z = true → s ≤ a.lvl.lev z := by sorry
