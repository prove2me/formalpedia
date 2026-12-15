-- Prove2me | Theorems.hex_57.hex_48.Thm_LangtonsAnt_highwayConjecture_iff_chains
-- name    : LangtonsAnt.highwayConjecture_iff_chains
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:27.499183+00:00
-- url     : https://prove2.me/theorems/5748ccf9-0905-5a18-bfd1-78523f3e49c6
-- title:
--   Equivalence of the Highway Conjecture with contact-chain closure
-- statement:
--   The full Highway Conjecture (`HighwayConjecture`: every finite initial black-cell configuration enters the period-$104$ highway) holds if and only if the blank-grid contact-chain tree is closed at every finite depth $k \in \mathbb{N}$:
--
--   $$\mathrm{HighwayConjecture} \iff \forall k \in \mathbb{N},\; \mathrm{Closed}\; k\; []\; 0.$$
--
--   This reformulates the general Highway Conjecture and every fixed-$k$ black-cell case into a single inductive tree-closure framework.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Chains.lean#L313-L324

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
open LangtonsAnt

theorem LangtonsAnt.highwayConjecture_iff_chains : HighwayConjecture ↔ ∀ ζ T, Chain ζ T → Good ζ := by sorry
