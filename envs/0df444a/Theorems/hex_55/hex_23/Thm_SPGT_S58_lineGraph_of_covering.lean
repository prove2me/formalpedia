-- Prove2me | Theorems.hex_55.hex_23.Thm_SPGT_S58_lineGraph_of_covering
-- name    : SPGT.S58.lineGraph_of_covering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:36.277755+00:00
-- url     : https://prove2.me/theorems/5523267a-4275-5bc4-a90d-8d4da20abd94
-- title:
--   A graph equal to an appearance is a line graph of a bipartite graph
-- statement:
--   Let $J$ be a graph and let $L(H)$ be an appearance of $J$ in a graph $G$ (so $H$ is a bipartite subdivision of $J$ and $L(H)$ is an induced subgraph of $G$). If every vertex of $G$ belongs to $L(H)$, i.e. $G=L(H)$, then $G$ is isomorphic to the line graph of a bipartite graph.
--
--   This is the first outcome of CRST 5.4 rephrased as the conclusion of 5.1.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 76, proof of 5.1 assuming 5.4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lineGraph_of_covering {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) (hcov : ∀ x, x ∈ appVerts J R) :
    IsLineGraphOfBipartite G := by sorry

end SPGT.S58
