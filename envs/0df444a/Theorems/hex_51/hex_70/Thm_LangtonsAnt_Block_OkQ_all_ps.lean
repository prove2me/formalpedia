-- Prove2me | Theorems.hex_51.hex_70.Thm_LangtonsAnt_Block_OkQ_all_ps
-- name    : LangtonsAnt.Block.OkQ.all_ps
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.457793+00:00
-- url     : https://prove2.me/theorems/517018ce-1238-5e48-93ac-3cb3e8c2fc07
-- title:
--   Transfer of position-list predicates to all steps of a $q$-step block
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, and $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ` (section variables in scope), and let $p : \mathrm{Cell} \to \mathrm{Bool}$ be a boolean predicate on cells. If every cell in the recorded list $b.\mathrm{ps}$ satisfies $p$ (i.e., `b.ps.all p = true`), then $p$ holds at every ant position during the $q$ steps of the block:
--
--   $$b.\mathrm{ps}.\mathrm{all}\; p = \mathrm{true} \implies \forall i < q,\; p\bigl((\mathrm{run}\; i\; \tau).\mathrm{pos}\bigr) = \mathrm{true}.$$
--
--   This lemma converts list-level boolean checks on `b.ps` into universal trajectory bounds across arbitrary-length crossing and clearance blocks.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Block.OkQ.all_ps` in module `LangtonsAnt.Lanes` (lines 87–91).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L87-L91

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)
include hb

theorem LangtonsAnt.Block.OkQ.all_ps {p : Cell → Bool} (h : b.ps.all p = true) : ∀ i, i < q → p (run i τ).pos = true := by sorry
