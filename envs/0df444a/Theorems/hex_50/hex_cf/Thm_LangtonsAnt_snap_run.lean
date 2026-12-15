-- Prove2me | Theorems.hex_50.hex_cf.Thm_LangtonsAnt_snap_run
-- name    : LangtonsAnt.snap_run
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:25.072956+00:00
-- url     : https://prove2.me/theorems/50cfec52-7c17-59ed-9819-f402167d9627
-- title:
--   Exact state snapshot at first contact with an added black cell
-- statement:
--   Let $z \in \mathbb{Z}^2$, $\zeta : \mathrm{List}\; \mathrm{Cell}$, $t \in \mathbb{N}$, and $c : \mathrm{CSt}$ be a computable state. Assume that the $\zeta$-ant avoids $z$ strictly before step $t$ ($\forall s < t,\; (\mathrm{run}\; s\; (\mathrm{ofCells}\; \zeta)).\mathrm{pos} \ne z$) and that $c.\mathrm{abs} = \mathrm{run}\; t\; (\mathrm{ofCells}\; \zeta)$. Then inserting $z$ as a black cell into $c$ yields the exact state of `ofCells (z :: ζ)` at step $t$:
--
--   $$(c.\mathrm{withBlack}\; z).\mathrm{abs} = \mathrm{run}\; t\; \bigl(\mathrm{ofCells}\; (z :: \zeta)\bigr).$$
--
--   This allows single-state closure algorithms to advance along the parent trajectory once and fork child states in $O(1)$ time at each first contact without restarting from step $0$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.snap_run` in module `LangtonsAnt.ChainClosure` (lines 88–109).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainClosure.lean#L88-L109

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
open LangtonsAnt

theorem LangtonsAnt.snap_run {z : Cell} {ζ : List Cell} {t : Nat} {c : CSt}
    (h : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) (hc : c.abs = run t (ofCells ζ)) :
    (c.withBlack z).abs = run t (ofCells (z :: ζ)) := by sorry
