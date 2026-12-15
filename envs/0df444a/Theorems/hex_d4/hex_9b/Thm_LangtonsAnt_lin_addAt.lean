-- Prove2me | Theorems.hex_d4.hex_9b.Thm_LangtonsAnt_lin_addAt
-- name    : LangtonsAnt.lin_addAt
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:27.559606+00:00
-- url     : https://prove2.me/theorems/d49ba0f5-c0bc-5533-9d8d-ea8a4c067cc0
-- title:
--   Linear evaluation after adding a vector at a single parameter index
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$ be a parameter assignment, $v \in \mathbb{Z}^2$, $j, i \in \mathbb{N}$, and $l : \mathrm{List}\; \mathrm{Cell}$ with $j < l.\mathrm{length}$. Then evaluating the linear combination `lin ν i` (which weights entry $t$ by $\nu(i + t)$) after adding $v$ at index $j$ adds $\nu(i + j) \cdot v$ to the result:
--
--   $$j < l.\mathrm{length} \implies \mathrm{lin}\; \nu\; i\; (\mathrm{addAt}\; v\; j\; l) = \nu(i + j) \cdot v + \mathrm{lin}\; \nu\; i\; l.$$
--
--   This linearity identity lets each stretch in a line accumulate its contribution into the corresponding parameter coordinate of a box.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.lin_addAt` in module `LangtonsAnt.CoverBox` (lines 241–256).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L241-L256

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.lin_addAt (ν : Nat → Nat) (v : Cell) : ∀ (j : Nat) (l : List Cell) (i : Nat), j < l.length →
    lin ν i (addAt v j l) = Cell.nsmul (ν (i + j)) v + lin ν i l := by sorry
