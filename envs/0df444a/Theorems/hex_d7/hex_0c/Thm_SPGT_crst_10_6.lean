-- Prove2me | Theorems.hex_d7.hex_0c.Thm_SPGT_crst_10_6
-- name    : SPGT.crst_10_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:01.672874+00:00
-- url     : https://prove2.me/theorems/d70c6309-424c-5386-b63c-577d182441ad
-- title:
--   CRST 10.6: the even prism
-- statement:
--   Let $G$ be a Berge graph with no nondegenerate appearance of $K_4$. If $G$ contains an even prism (a prism all of whose three paths have even length) as an induced subgraph, then either $G$ itself is an even prism with exactly nine vertices, or $G$ admits a proper 2-join, or $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 119, Theorem 10.6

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

theorem crst_10_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (h1 : ¬ AppearsK4Nondegenerate G) (hP : ContainsEvenPrism G) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT
