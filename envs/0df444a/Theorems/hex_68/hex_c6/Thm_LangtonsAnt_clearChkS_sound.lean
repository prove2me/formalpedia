-- Prove2me | Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
-- name    : LangtonsAnt.clearChkS_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.551191+00:00
-- url     : https://prove2.me/theorems/68c66b76-1211-53ec-b81b-82fed8134584
-- title:
--   Soundness of the seam-clearance check for $q$-step blocks and scaled drifts
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ`, and let $a : \mathrm{SDrift}$ (section variables in scope). For any seam level $s \in \mathbb{Z}$, if `clearChkS a b.ps b.c'.pos s = true`, then `Clear a.lvl s q τ` holds:
--
--   $$\mathrm{clearChkS}\; a\; b.\mathrm{ps}\; b.c'.\mathrm{pos}\; s = \mathrm{true} \implies \bigl(\forall i \le q,\; a.\mathrm{lvl}.\mathrm{lev}((\mathrm{run}\; i\; \tau).\mathrm{pos}) < s - 4\bigr) \lor \bigl(\forall i \le q,\; s \le a.\mathrm{lvl}.\mathrm{lev}((\mathrm{run}\; i\; \tau).\mathrm{pos})\bigr).$$
--
--   This verifies that the ant remains strictly clear of the four fill levels $[s - 4, s)$ throughout a $q$-step block.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.clearChkS_sound` in module `LangtonsAnt.Lanes` (lines 337–352).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L337-L352

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem LangtonsAnt.clearChkS_sound {s : Int} (h : clearChkS a b.ps b.c'.pos s = true) : Clear a.lvl s q τ := by sorry
