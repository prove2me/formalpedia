-- Prove2me | Theorems.hex_d0.hex_01.Thm_LangtonsAnt_moveCell_perp
-- name    : LangtonsAnt.moveCell_perp
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.83601+00:00
-- url     : https://prove2.me/theorems/d001a7fc-8b6e-5b4e-87b1-bcf3c676dc36
-- title:
--   Independence of cell displacement for perpendicular stretches
-- statement:
--   Let $L_1, L_2 : \mathrm{Leveling}$ satisfy $\mathrm{Perp}(L_1, L_2)$, let $a, b \in \mathbb{Z}$, $n_1, n_2 \in \mathbb{N}$, and $z \in \mathbb{Z}^2$. Then whether the outer map $\mathrm{moveCell}(L_1, a, n_1)$ translates $\mathrm{moveCell}(L_2, b, n_2, z)$ by $+n_1 \cdot L_1.u$ depends only on the original outer level $L_1.\mathrm{lev}(z)$:
--
--   $$\mathrm{moveCell}\bigl(L_1, a, n_1, \mathrm{moveCell}(L_2, b, n_2, z)\bigr) = \begin{cases} \mathrm{moveCell}(L_2, b, n_2, z) & \text{if } L_1.\mathrm{lev}(z) < a, \\ \mathrm{moveCell}(L_2, b, n_2, z) + n_1 \cdot L_1.u & \text{otherwise.} \end{cases}$$
--
--   This decouples the two parameters when computing explicit black-cell coordinates for perpendicular families.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 2016–2027).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L2016-L2027

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.moveCell_perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (a b : Int) (n₁ n₂ : Nat) (z : Cell) :
    moveCell L₁ a n₁ (moveCell L₂ b n₂ z) =
      if L₁.lev z < a then moveCell L₂ b n₂ z else moveCell L₂ b n₂ z + Cell.nsmul n₁ L₁.u := by sorry
