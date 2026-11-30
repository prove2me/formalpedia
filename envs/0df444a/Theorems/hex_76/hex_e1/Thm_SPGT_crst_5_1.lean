-- Prove2me | Theorems.hex_76.hex_e1.Thm_SPGT_crst_5_1
-- name    : SPGT.crst_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:03.164141+00:00
-- url     : https://prove2.me/theorems/76e1f8e3-a512-537d-9ab3-30e58e713249
-- title:
--   CRST 5.1: nondegenerate appearance of $K_4$
-- statement:
--   Let $G$ be a Berge graph, and assume that $G$ contains a nondegenerate appearance of $K_4$, that is, $L(H)$ is an induced subgraph of $G$ for some bipartite subdivision $H$ of $K_4$ such that no 4-cycle of $H$ contains the four branch vertices of $H$. Then either $G$ is the line graph of a bipartite graph, or $G$ admits a proper 2-join, or $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 72, Theorem 5.1 (proved via 5.4 = 8.6)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem crst_5_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hA : AppearsK4Nondegenerate G) :
    IsLineGraphOfBipartite G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT
