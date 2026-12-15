-- Prove2me | Theorems.hex_c0.hex_73.Thm_LangtonsAnt_memberL_eq
-- name    : LangtonsAnt.memberL_eq
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.966315+00:00
-- url     : https://prove2.me/theorems/c07395fb-cb49-52b8-ae5c-4765107967e7
-- title:
--   Identification of stacked base states with parametric family members
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$, $cs : \mathrm{List}\; \mathrm{Spec}$, and $\mathrm{cells} : \mathrm{List}\; \mathrm{Cell}$. Suppose $\mathrm{Stacked}\; (\mathrm{layers}\; \nu\; cs)$ holds and `startChk cs cells = true` (every seam satisfies $a.s \ge 5$ and no cell of `cells` lies in any fill band $[a.s - 4, a.s)$). Then applying the stack of stretches to `ofCells cells` produces the parametric family member `memberL ν cs cells`:
--
--   $$\mathrm{stack}\; (\mathrm{layers}\; \nu\; cs)\; (\mathrm{ofCells}\; \mathrm{cells}) = \mathrm{memberL}\; \nu\; cs\; \mathrm{cells} = \mathrm{ofCells}\; \bigl(\mathrm{cells}.\mathrm{map}\; (\mathrm{moveBy}\; \nu\; cs)\bigr).$$
--
--   This bridges the abstract stacked-state model of the Multi-Corridor Insertion Theorem to the concrete black-cell lists of parametric families.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.memberL_eq` in module `LangtonsAnt.CheckerMany` (lines 514–554).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L514-L554

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt

theorem LangtonsAnt.memberL_eq (ν : Nat → Nat) (cs : List Spec) (cells : List Cell) (hst : Stacked (layers ν cs))
    (hw : startChk cs cells = true) : stack (layers ν cs) (ofCells cells) = memberL ν cs cells := by sorry
