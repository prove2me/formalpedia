-- Prove2me | Theorems.hex_96.hex_68.Thm_SPGT_S58_enlargement_edge_lt
-- name    : SPGT.S58.enlargement_edge_lt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:39.434684+00:00
-- url     : https://prove2.me/theorems/966868b6-3a4b-5843-bb75-fa7394535d19
-- title:
--   A $J$-enlargement has more edges than $J$
-- statement:
--   Let $J$ be a graph and let $J'$ be a $J$-enlargement, i.e. a 3-connected graph having a proper subgraph that is a subdivision of $J$. Then
--
--   $$|E(J)|<|E(J')|.$$
--
--   This makes 'maximal under $J$-enlargement' well-founded in the proof of CRST 5.1.
--
--   **Formalization Note** The subdivision is given by an injection of $V(J)$ into $V(J')$ and internally disjoint tracks of $J'$ for the edges of $J$; properness is witnessed by an edge of $J'$ on no track.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 75-76, definition of J-enlargement and proof of 5.1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem enlargement_edge_lt {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W']
    [DecidableEq W'] (J : SimpleGraph W) (J' : SimpleGraph W') (h : IsEnlargement J J') :
    J.edgeSet.ncard < J'.edgeSet.ncard := by sorry

end SPGT.S58
