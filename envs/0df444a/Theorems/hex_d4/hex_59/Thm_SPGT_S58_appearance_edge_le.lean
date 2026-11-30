-- Prove2me | Theorems.hex_d4.hex_59.Thm_SPGT_S58_appearance_edge_le
-- name    : SPGT.S58.appearance_edge_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:46.770619+00:00
-- url     : https://prove2.me/theorems/d459a159-46ff-48c3-9c91-789022656593
-- title:
--   An appearance of $J$ uses at least $|E(J)|$ vertices
-- statement:
--   If a graph $J$ has an appearance $L(H)$ in a finite graph $G$, then
--
--   $$|E(J)|\le |V(G)|.$$
--
--   Indeed the rungs of the edges of $J$ are nonempty and pairwise disjoint. This bounds the size of graphs appearing in $G$, so that a 3-connected graph $J$ maximal under enlargement with a (nondegenerate) appearance exists, as used in the proof of CRST 5.1.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 76, proof of 5.1 assuming 5.4 (choice of a maximal J)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem appearance_edge_le {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) : J.edgeSet.ncard ≤ Fintype.card V := by sorry

end SPGT.S58
