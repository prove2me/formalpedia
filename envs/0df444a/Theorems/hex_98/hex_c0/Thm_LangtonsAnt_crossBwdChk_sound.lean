-- Prove2me | Theorems.hex_98.hex_c0.Thm_LangtonsAnt_crossBwdChk_sound
-- name    : LangtonsAnt.crossBwdChk_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:21.033098+00:00
-- url     : https://prove2.me/theorems/98c00428-1d17-5004-88f9-d026e538c2c8
-- title:
--   Soundness of the executable backward-crossing checker
-- statement:
--   Let $d : \mathrm{Drift}$, let $b : \mathrm{Block}$ satisfy `b.Ok τ`, and let $s, s_p \in \mathbb{Z}$. If `crossBwdChk d b s sp = true`, then the $P$-step block starting at $\tau$ satisfies `CrossBackward d.lvl P τ s sp`: the ant shifts by $-d.\mathrm{vec}$ with unchanged heading, stays within levels $[s + 4, s_p - 5]$ throughout $i < P$, has periodic initial coloring on $[s, s + 4)$, and satisfies $(\mathrm{run}_P(\tau)).\mathrm{col}(z) = \tau.\mathrm{col}(z + d.\mathrm{vec})$ on $[s, s_p - 4)$.
--
--   This certifies Lemma 3.4(b) backward-crossing transitions from finite boolean checks.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.crossBwdChk_sound` in `LangtonsAnt.Checker` (lines 368–391).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L368-L391

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.crossBwdChk_sound {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {s sp : Int}
    (h : crossBwdChk d b s sp = true) : CrossBackward d.lvl P τ s sp := by sorry
