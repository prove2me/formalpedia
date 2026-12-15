-- Prove2me | Theorems.hex_5d.hex_57.Thm_LangtonsAnt_crossFwdChkS_sound
-- name    : LangtonsAnt.crossFwdChkS_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.419729+00:00
-- url     : https://prove2.me/theorems/5d572a6a-5101-5284-9b10-1cf11de9c208
-- title:
--   Soundness of the forward-crossing check for $q$-step blocks and scaled drifts
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ`, and let $a : \mathrm{SDrift}$ (section variables in scope). For seam levels $s_m, s \in \mathbb{Z}$, if `crossFwdChkS a b sm s = true`, then the $q$-step block from $\tau$ satisfies the forward-crossing predicate `CrossForward a.lvl q τ sm s`:
--
--   $$\mathrm{crossFwdChkS}\; a\; b\; s_m\; s = \mathrm{true} \implies \mathrm{CrossForward}\; a.\mathrm{lvl}\; q\; \tau\; s_m\; s.$$
--
--   Concretely, over $q$ steps the ant translates by $+a.\mathrm{lvl}.u$, preserves its heading, stays within levels $[s_m + 4, s - 5]$, begins periodic on $[s_m, s_m + 4)$, and shifts the coloring by $+a.\mathrm{lvl}.u$ on $[s_m, s - 4)$.
--
--   This enables executable verification of arbitrary-length forward lane crossings in multi-stretch guards.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.crossFwdChkS_sound` in module `LangtonsAnt.Lanes` (lines 285–309).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L285-L309

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem LangtonsAnt.crossFwdChkS_sound {sm s : Int} (h : crossFwdChkS a b sm s = true) :
    CrossForward a.lvl q τ sm s := by sorry
