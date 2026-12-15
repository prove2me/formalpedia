-- Prove2me | Theorems.hex_60.hex_12.Thm_LangtonsAnt_boxSub_at
-- name    : LangtonsAnt.boxSub_at
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:27.576927+00:00
-- url     : https://prove2.me/theorems/6012f18a-058a-5497-9825-8783b7411053
-- title:
--   Evaluation semantics of affine parameter substitution on a box
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$ be a parameter assignment, $j, a, b \in \mathbb{N}$, and $B : \mathrm{Box}$ be a parametric box (a list of base-cell and direction-vector pairs $(c_0, [v_0, v_1, \dots])$ evaluated at $\nu$ by $c_0 + \sum_t \nu(t)\, v_t$). Then evaluating the substituted box `boxSub j a b B` at $\nu$ yields the same cell list as evaluating $B$ with parameter $j$ replaced by $a + b \cdot \nu(j)$:
--
--   $$\mathrm{boxAt}\; (\mathrm{boxSub}\; j\; a\; b\; B)\; \nu = \mathrm{boxAt}\; B\; \bigl(\mathrm{upd}\; \nu\; j\; (a + b \cdot \nu(j))\bigr).$$
--
--   This unifies fixed-value ($b = 0$), lower-bound ($b = 1$), and congruence-class ($b = p$) box decompositions in box-covering trees.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.boxSub_at` in module `LangtonsAnt.CoverBox` (lines 179–185).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L179-L185

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.boxSub_at (ν : Nat → Nat) (j a b : Nat) (B : Box) :
    boxAt (boxSub j a b B) ν = boxAt B (upd ν j (a + b * ν j)) := by sorry
