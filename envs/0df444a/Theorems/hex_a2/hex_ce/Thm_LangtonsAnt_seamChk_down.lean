-- Prove2me | Theorems.hex_a2.hex_ce.Thm_LangtonsAnt_seamChk_down
-- name    : LangtonsAnt.seamChk_down
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.906169+00:00
-- url     : https://prove2.me/theorems/a2ce7377-3055-5e8b-b06c-18bf0b82eeca
-- title:
--   Soundness of the seam-move checker for downward seam shifts
-- statement:
--   Let $d : \mathrm{Drift}$, $b : \mathrm{Block}$ satisfy `b.Ok τ`, and $s, s' \in \mathbb{Z}$ satisfy $\neg (s \le s')$ (i.e., $s' < s$). If `seamChk d b s s' = true`, then the coloring of $\tau$ is $d.\mathrm{lvl}.u$-periodic on $[s', s)$ and the ant of $\tau$ lies outside $[s', s)$:
--
--   $$\left(\forall z,\; s' \le d.\mathrm{lvl}.\mathrm{lev}(z) < s \implies \tau.\mathrm{col}(z) = \tau.\mathrm{col}(z - d.\mathrm{lvl}.u)\right) \;\land\; \left(d.\mathrm{lvl}.\mathrm{lev}(\tau.\mathrm{pos}) < s' \lor s \le d.\mathrm{lvl}.\mathrm{lev}(\tau.\mathrm{pos})\right).$$
--
--   This discharges the hypotheses of downward seam-repositioning rules (`seamDown`) across executable guard checkers.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.seamChk_down` in `LangtonsAnt.Checker` (lines 316–325).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L316-L325

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.seamChk_down {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {s s' : Int} (hs : ¬ s ≤ s')
    (h : seamChk d b s s' = true) :
    (∀ z, s' ≤ d.lvl.lev z → d.lvl.lev z < s → τ.col z = τ.col (z - d.lvl.u)) ∧
    (d.lvl.lev τ.pos < s' ∨ s ≤ d.lvl.lev τ.pos) := by sorry
