-- Prove2me | Theorems.hex_d8.hex_ba.Thm_LangtonsAnt_farSeen_true
-- name    : LangtonsAnt.farSeen_true
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.160351+00:00
-- url     : https://prove2.me/theorems/d8ba107c-a8ce-5d01-99f2-3bebf5305d07
-- title:
--   Earlier highway-window visit witnessed by the far-seen filter
-- statement:
--   Let $j \in \mathbb{N}$ satisfy `farSeen j = true` (where `farSeen j` tests whether the blank-grid cell at step $P \cdot 141 + j$ appears in the $P \cdot 40 + j$ steps starting at block $101$, with $P = 104$). Then there exists an offset $i \in \mathbb{N}$ such that:
--
--   $$\exists i < P \cdot 40 + j, \quad \mathrm{bpos}(P \cdot 101 + i) = \mathrm{bpos}(P \cdot 141 + j).$$
--
--   This lemma shows that any residue $j < 104$ skipped by `checkFar j toks` represents a cell already visited on the highway window from block $101$, hence never a first visit in any far period.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.farSeen_true` in module `LangtonsAnt.TwoCells` (lines 223–230).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/TwoCells.lean#L223-L230

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
open LangtonsAnt

theorem LangtonsAnt.farSeen_true {j : Nat} (h : farSeen j = true) :
    ∃ i, i < P * 40 + j ∧ bpos (P * 101 + i) = bpos (P * 141 + j) := by sorry
