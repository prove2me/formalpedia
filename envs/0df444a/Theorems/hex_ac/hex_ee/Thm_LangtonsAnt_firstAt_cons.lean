-- Prove2me | Theorems.hex_ac.hex_ee.Thm_LangtonsAnt_firstAt_cons
-- name    : LangtonsAnt.firstAt_cons
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:25.056164+00:00
-- url     : https://prove2.me/theorems/aceee935-f13a-5930-90aa-8d7f315a5667
-- title:
--   Preservation of first-visit time when prepending the contacted cell
-- statement:
--   Let $z \in \mathbb{Z}^2$, $\zeta : \mathrm{List}\; \mathrm{Cell}$, and $t \in \mathbb{N}$ satisfy $(\mathrm{run}\; t\; (\mathrm{ofCells}\; \zeta)).\mathrm{pos} = z$ and $\forall s < t,\; (\mathrm{run}\; s\; (\mathrm{ofCells}\; \zeta)).\mathrm{pos} \ne z$. Then the extended state `ofCells (z :: ζ)` also visits its head cell $z$ for the first time at step $t$:
--
--   $$\mathrm{FirstAt}\; (z :: \zeta)\; t,$$
--
--   meaning $(\mathrm{run}\; t\; (\mathrm{ofCells}\; (z :: \zeta))).\mathrm{pos} = z$ and $\forall s < t,\; (\mathrm{run}\; s\; (\mathrm{ofCells}\; (z :: \zeta))).\mathrm{pos} \ne z$.
--
--   This supplies the `FirstAt` precondition required to invoke box-closure verifiers (`BoxSound`) on child contact chains.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.firstAt_cons` in module `LangtonsAnt.ChainClosure` (lines 119–124).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainClosure.lean#L119-L124

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
open LangtonsAnt

theorem LangtonsAnt.firstAt_cons {z : Cell} {ζ : List Cell} {t : Nat} (hpos : (run t (ofCells ζ)).pos = z)
    (h : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) : FirstAt (z :: ζ) t := by sorry
