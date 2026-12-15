-- Prove2me | Theorems.hex_84.hex_86.Thm_LangtonsAnt_step_stretch
-- name    : LangtonsAnt.step_stretch
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.261692+00:00
-- url     : https://prove2.me/theorems/84860611-987b-5a6a-b764-f3d30dc4b8e8
-- title:
--   Single-step commutation with one-period seam stretching
-- statement:
--   Let $L : \mathrm{Leveling}$ be a leveling (a drift vector $L.u \in \mathbb{Z}^2$ and level map $L.\mathrm{lev} : \mathbb{Z}^2 \to \mathbb{Z}$ satisfying $L.\mathrm{lev}(z + L.u) = L.\mathrm{lev}(z) + 4$), let $s \in \mathbb{Z}$ be a seam, and let $\sigma : \mathrm{State}$. Writing $\mathrm{stretch}(L, s, \sigma)$ for the state that shifts all cells (and the ant, if present) at levels $\ge s$ by $+L.u$ and fills $[s, s+4)$ with a copy of $[s-4, s)$, suppose the step stays on one side of the seam without standing in the fill strip:
--
--   $$\bigl(L.\mathrm{lev}(\sigma.\mathrm{pos}) < s - 4 \;\land\; L.\mathrm{lev}((\mathrm{step}(\sigma)).\mathrm{pos}) < s\bigr) \;\lor\; \bigl(s \le L.\mathrm{lev}(\sigma.\mathrm{pos}) \;\land\; s \le L.\mathrm{lev}((\mathrm{step}(\sigma)).\mathrm{pos})\bigr).$$
--
--   Then one step commutes with stretching: $\mathrm{step}(\mathrm{stretch}(L, s, \sigma)) = \mathrm{stretch}(L, s, \mathrm{step}(\sigma))$. This is the one-step, one-period form of Lemma 3.2 governing seam-avoiding transitions.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 107–166).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L107-L166

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.step_stretch (L : Leveling) (s : Int) (σ : State)
    (h : (L.lev σ.pos < s - 4 ∧ L.lev (step σ).pos < s) ∨
         (s ≤ L.lev σ.pos ∧ s ≤ L.lev (step σ).pos)) :
    step (stretch L s σ) = stretch L s (step σ) := by sorry
