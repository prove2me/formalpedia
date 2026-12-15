-- Prove2me | Theorems.hex_cb.hex_cc.Thm_LangtonsAnt_onHighway_of_chains
-- name    : LangtonsAnt.onHighway_of_chains
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.516863+00:00
-- url     : https://prove2.me/theorems/cbcc4fcc-0ea6-5808-8027-ce98e4fb07b4
-- title:
--   Reduction of `AtMostBlack m` highway reachability to contact chains
-- statement:
--   Let $m \in \mathbb{N}$ and suppose every contact chain of at most $m$ cells reaches the highway from the origin facing north:
--
--   $$\forall \zeta\; T,\; \mathrm{Chain}\; \zeta\; T \implies \zeta.\mathrm{length} \le m \implies \mathrm{Good}\; \zeta.$$
--
--   Then every state $\sigma$ of Langton's ant on $\mathbb{Z}^2$ (arbitrary starting cell and heading) whose grid has at most $m$ black cells ($\mathrm{AtMostBlack}\; m\; \sigma$) satisfies $\mathrm{OnHighway}\; \sigma$.
--
--   This theorem reduces the $m$-black-cell case of the Highway Conjecture for arbitrary initial positions and headings entirely to contact chains of length at most $m$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.onHighway_of_chains` in module `LangtonsAnt.Chains` (lines 292–301).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Chains.lean#L292-L301

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
open LangtonsAnt

theorem LangtonsAnt.onHighway_of_chains (m : Nat) (h : ∀ ζ T, Chain ζ T → ζ.length ≤ m → Good ζ)
    (σ : State) (hσ : AtMostBlack m σ) : OnHighway σ := by sorry
