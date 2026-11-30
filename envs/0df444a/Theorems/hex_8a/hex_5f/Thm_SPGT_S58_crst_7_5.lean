-- Prove2me | Theorems.hex_8a.hex_5f.Thm_SPGT_S58_crst_7_5
-- name    : SPGT.S58.crst_7_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:36.27062+00:00
-- url     : https://prove2.me/theorems/8a5f93bf-7020-5652-9830-1acea8e91bed
-- title:
--   CRST 7.5: overshadowed appearances
-- statement:
--   Let $G$ be Berge and let $L(H)$ be an overshadowed appearance in $G$ of a 3-connected graph $J$: some branch of $H$ with ends $c_1,c_2$ has odd length at least $3$, and some vertex of $G$ is nonadjacent to at most one vertex of $\delta_H(c_1)$ and at most one of $\delta_H(c_2)$. Then either
--
--   1. some $J$-enlargement has a nondegenerate appearance in $G$, or
--   2. $G$ admits a balanced skew partition.
--
--   This is the main theorem of CRST §7 (rung replacement).
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 94, Theorem 7.5

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_7_5 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (hO : IsOvershadowed J G R) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT.S58
