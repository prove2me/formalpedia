-- Prove2me | Theorems.hex_70.hex_23.Thm_LangtonsAnt_periodicChkS_sound
-- name    : LangtonsAnt.periodicChkS_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.744635+00:00
-- url     : https://prove2.me/theorems/7023fccf-ee94-575f-b399-a6655f57506e
-- title:
--   Soundness of the scaled-drift periodicity check on a level band
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ`, and let $a : \mathrm{SDrift}$ (section variables in scope). For integers $\mathrm{lo}, \mathrm{hi} \in \mathbb{Z}$, if `periodicChkS a b lo hi = true`, then the coloring of $\tau$ is periodic with shift vector $a.\mathrm{lvl}.u$ across the scaled level interval $[\mathrm{lo}, \mathrm{hi})$:
--
--   $$\forall z \in \mathbb{Z}^2, \quad \mathrm{lo} \le a.\mathrm{lvl}.\mathrm{lev}(z) < \mathrm{hi} \implies \tau.\mathrm{col}(z) = \tau.\mathrm{col}(z - a.\mathrm{lvl}.u).$$
--
--   This underpins the executable verification of periodic bands for seam movements and forward/backward crossings along multi-period lanes.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.periodicChkS_sound` in module `LangtonsAnt.Lanes` (lines 247–263).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L247-L263

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem LangtonsAnt.periodicChkS_sound {lo hi : Int} (h : periodicChkS a b lo hi = true) :
    ∀ z, lo ≤ a.lvl.lev z → a.lvl.lev z < hi → τ.col z = τ.col (z - a.lvl.u) := by sorry
