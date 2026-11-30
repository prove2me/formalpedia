-- Prove2me | Theorems.hex_97.hex_b4.Thm_SPGT_S58_crst_5_3
-- name    : SPGT.S58.crst_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:46.703884+00:00
-- url     : https://prove2.me/theorems/97b46eb7-846e-514c-9daf-d11edf64ce33
-- title:
--   CRST 5.3: cyclically 3-connected bipartite $H$ is $K_{3,3}$, a $K_4$-subdivision, or contains a nondegenerate $K_4$-subdivision
-- statement:
--   Let $J$ be a 3-connected graph and let $L(H)$ be an appearance of $J$ in a graph $G$, where $H$ is a bipartite subdivision of $J$. Then one of the following holds:
--
--   1. $H=K_{3,3}$ (that is, $J\cong K_{3,3}$ and every branch of $H$ has length one);
--   2. $J\cong K_4$, i.e. $H$ is a subdivision of $K_4$;
--   3. $K_4$ has a nondegenerate appearance in $G$.
--
--   This is CRST 5.3 (a bipartite cyclically 3-connected graph $H$ is $K_{3,3}$, a subdivision of $K_4$, or has a subgraph $H'$ that is a subdivision of $K_4$ with $L(H')$ nondegenerate) stated for appearances: $L(H')$ is an induced subgraph of $L(H)$, hence of $G$. It is used in the proof of 5.2.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 74, Theorem 5.3

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_5_3 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (hJ : IsThreeConn J) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) :
    IsK33App J R ∨ IsK4Graph J ∨ AppearsK4Nondegenerate G := by sorry

end SPGT.S58
