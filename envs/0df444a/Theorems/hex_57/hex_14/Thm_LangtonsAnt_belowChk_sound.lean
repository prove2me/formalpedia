-- Prove2me | Theorems.hex_57.hex_14.Thm_LangtonsAnt_belowChk_sound
-- name    : LangtonsAnt.belowChk_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:35.614824+00:00
-- url     : https://prove2.me/theorems/5714f29e-fdc2-55f0-93e0-c18c165d05bb
-- title:
--   Soundness of checking that a highway half-strip lies below a seam
-- statement:
--   Let $d, w : \mathrm{Drift}$, $r : \mathrm{Strip}$, and $s \in \mathbb{Z}$. If `belowChk d w r s = true`, then every cell in the $w$-half-strip $r$ has $d$-level strictly below $s$:
--
--   $$\forall z \in \mathbb{Z}^2,\; \mathrm{inStrip}(w, r, z) = \mathrm{true} \implies d.\mathrm{lvl}.\mathrm{lev}(z) < s.$$
--
--   This certifies the low-side region hypothesis needed to transfer a final highway certificate across stretched corridors.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.belowChk_sound` in `LangtonsAnt.Checker` (lines 505–515).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L505-L515

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.belowChk_sound {d w : Drift} {r : Strip} {s : Int} (h : belowChk d w r s = true) :
    ∀ z, inStrip w r z = true → d.lvl.lev z < s := by sorry
