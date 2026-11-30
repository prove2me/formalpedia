-- Prove2me | Theorems.hex_5c.hex_44.Thm_SPGT_S9B_claim3
-- name    : SPGT.S9B.claim3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:10.628706+00:00
-- url     : https://prove2.me/theorems/5c4437eb-ebb0-407c-bb7d-45b72914e285
-- title:
--   CRST 9.6, claim (3): a striation covering the whole graph
-- statement:
--   Let $G$ be a Berge graph and $L$ a striation in $G$ whose strips and antistrips cover every vertex of $G$, that is $V(G)=V(L)$. Then $G$ is a double split graph, or $G$ admits a proper 2-join, or $\overline G$ admits a proper 2-join.
--
--   This is claim (3) in the proof of 9.6 (the case $M=N=\emptyset$): by 9.1 one may assume all antirungs have length one; then a strip with more than two vertices gives a proper 2-join $(V(S_1),V(L)\setminus V(S_1))$, and if every strip and every antistrip has exactly two vertices, $G$ is a double split graph.
--
--   **Formalization Note** Strips, antistrips, striations, local and resolving sets are those of the mission's `StrongPerfectGraph.DoubleSplit` definitions; lengths of rungs are numbers of edges, so a rung of length one is a list with two vertices.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02 , Section 9, proof of 9.6 (p. 117-118), claim (3)

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9B

theorem claim3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (L : Striation V) (hL : IsStriation G L) (hV : ∀ v : V, v ∈ L.verts) :
    IsDoubleSplit G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ := by sorry

end SPGT.S9B
