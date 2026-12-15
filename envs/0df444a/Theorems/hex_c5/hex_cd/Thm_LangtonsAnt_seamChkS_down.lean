-- Prove2me | Theorems.hex_c5.hex_cd.Thm_LangtonsAnt_seamChkS_down
-- name    : LangtonsAnt.seamChkS_down
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.286201+00:00
-- url     : https://prove2.me/theorems/c5cd885c-c530-5121-aff5-8465e03981da
-- title:
--   Soundness of the downward seam-shift check for scaled drifts
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ`, and let $a : \mathrm{SDrift}$ (section variables in scope). Let $s, s' \in \mathbb{Z}$ satisfy $\neg(s \le s')$ (i.e., $s' < s$) and `seamChkS a b s s' = true`. Then:
--
--   $$\bigl(\forall z \in \mathbb{Z}^2,\; s' \le a.\mathrm{lvl}.\mathrm{lev}(z) < s \implies \tau.\mathrm{col}(z) = \tau.\mathrm{col}(z - a.\mathrm{lvl}.u)\bigr) \;\land\; \bigl(a.\mathrm{lvl}.\mathrm{lev}(\tau.\mathrm{pos}) < s' \lor s \le a.\mathrm{lvl}.\mathrm{lev}(\tau.\mathrm{pos})\bigr).$$
--
--   This verifies the periodicity and ant-avoidance preconditions required to move a scaled-drift seam downward from $s$ to $s'$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.seamChkS_down` in module `LangtonsAnt.Lanes` (lines 275–283).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean#L275-L283

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem LangtonsAnt.seamChkS_down {s s' : Int} (hs : ¬ s ≤ s') (h : seamChkS a b s s' = true) :
    (∀ z, s' ≤ a.lvl.lev z → a.lvl.lev z < s → τ.col z = τ.col (z - a.lvl.u)) ∧
    (a.lvl.lev τ.pos < s' ∨ s ≤ a.lvl.lev τ.pos) := by sorry
