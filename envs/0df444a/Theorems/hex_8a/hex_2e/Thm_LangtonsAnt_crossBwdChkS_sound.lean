-- Prove2me | Theorems.hex_8a.hex_2e.Thm_LangtonsAnt_crossBwdChkS_sound
-- name    : LangtonsAnt.crossBwdChkS_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.235316+00:00
-- url     : https://prove2.me/theorems/8a2e7938-9051-5f75-9d60-eda5d5af7537
-- title:
--   Soundness of the backward-crossing check for $q$-step blocks and scaled drifts
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ`, and let $a : \mathrm{SDrift}$ (section variables in scope). For seam levels $s, s_p \in \mathbb{Z}$, if `crossBwdChkS a b s sp = true`, then the $q$-step block from $\tau$ satisfies the backward-crossing predicate `CrossBackward a.lvl q τ s sp`:
--
--   $$\mathrm{crossBwdChkS}\; a\; b\; s\; s_p = \mathrm{true} \implies \mathrm{CrossBackward}\; a.\mathrm{lvl}\; q\; \tau\; s\; s_p.$$
--
--   Concretely, over $q$ steps the ant translates by $-a.\mathrm{lvl}.u$, preserves its heading, stays within levels $[s + 4, s_p - 5]$, begins periodic on $[s, s + 4)$, and satisfies $(\mathrm{run}\; q\; \tau).\mathrm{col}(z) = \tau.\mathrm{col}(z + a.\mathrm{lvl}.u)$ on $[s, s_p - 4)$.
--
--   This enables executable verification of arbitrary-length backward lane crossings in multi-stretch guards.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.crossBwdChkS_sound` in module `LangtonsAnt.Lanes` (lines 311–335).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L311-L335

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem LangtonsAnt.crossBwdChkS_sound {s sp : Int} (h : crossBwdChkS a b s sp = true) :
    CrossBackward a.lvl q τ s sp := by sorry
