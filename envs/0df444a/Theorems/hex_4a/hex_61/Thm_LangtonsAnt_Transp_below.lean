-- Prove2me | Theorems.hex_4a.hex_61.Thm_LangtonsAnt_Transp_below
-- name    : LangtonsAnt.Transp.below
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:19.112476+00:00
-- url     : https://prove2.me/theorems/4a619323-363f-589f-baea-0d8f2359d7ee
-- title:
--   Transparency of a stretch layer for the opposite leveling beyond its seam
-- statement:
--   Let $L$ be a leveling, $A$ a stretch layer with opposite leveling (`Opp L A.L`, meaning $A.L.\mathrm{lev}(z) = -L.\mathrm{lev}(z)$ for all $z \in \mathbb{Z}^2$), and let $\mathrm{lo}, \mathrm{hi} \in \mathbb{Z}$ satisfy $\mathrm{lo} \le \mathrm{hi}$ and $-A.s < \mathrm{lo}$. Then `Transp L lo hi A` holds.
--
--   This justifies stacking opposite-direction corridors whenever their seams are separated so that each layer's four-level buffer lies beyond the other's seam.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Transp.below` in `LangtonsAnt.StretchMany` (lines 948–970).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L948-L970

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.Transp.below {L : Leveling} {A : Layer} (h : Opp L A.L) {lo hi : Int} (h1 : lo ≤ hi)
    (h2 : -A.s < lo) : Transp L lo hi A := by sorry
