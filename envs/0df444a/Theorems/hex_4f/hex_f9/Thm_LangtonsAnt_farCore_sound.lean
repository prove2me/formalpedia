-- Prove2me | Theorems.hex_4f.hex_f9.Thm_LangtonsAnt_farCore_sound
-- name    : LangtonsAnt.farCore_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:53.017862+00:00
-- url     : https://prove2.me/theorems/4ff9d22a-2bc5-5645-9710-f3d701dc5496
-- title:
--   Soundness of the far-family covering check for two black cells
-- statement:
--   Let $z \in \mathbb{Z}^2$ be a base cell, $t_{\min} \in \mathbb{N}$, and $\mathrm{toks}$ a list of integer certificate tokens, and assume `farCore z tmin toks = true`. Then for every $n \in \mathbb{N}$, setting $z_1 = z + n \cdot \mathrm{Drift.mm.vec}$ (where $\mathrm{Drift.mm.vec} = (-2,-2)$ and $P = 104$):
--
--   $$\mathrm{Good}\; [z_1] \;\land\; \forall t \ge t_{\min} + P \cdot n,\; \forall z_2 \in \mathbb{Z}^2,\; \bigl(\mathrm{run}\; t\; (\mathrm{ofCells}\; [z_1])\bigr).\mathrm{pos} = z_2 \implies z_2 \ne z_1 \implies \mathrm{Good}\; [z_1, z_2],$$
--
--   where $\mathrm{Good}\; A$ asserts that the grid with black-cell list $A$ (ant at the origin facing north) reaches a period-$104$ highway.
--
--   This theorem settles an entire infinite family of far first cells and all second black cells encountered from their first-contact time onward from a single finite check.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.farCore_sound` in module `LangtonsAnt.TwoCells` (lines 78–177).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/TwoCells.lean#L78-L177

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
open LangtonsAnt

theorem LangtonsAnt.farCore_sound {z : Cell} {tmin : Nat} {toks : List Int} (h : farCore z tmin toks = true)
    (n : Nat) :
    Good [z + Cell.nsmul n Drift.mm.vec] ∧
    ∀ t, tmin + P * n ≤ t → ∀ z2, (run t (ofCells [z + Cell.nsmul n Drift.mm.vec])).pos = z2 →
      z2 ≠ z + Cell.nsmul n Drift.mm.vec → Good [z + Cell.nsmul n Drift.mm.vec, z2] := by sorry
