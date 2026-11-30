-- Prove2me | Theorems.hex_79.hex_40.Thm_SPGT_S9_bsp_compl
-- name    : SPGT.S9.bsp_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:07.509921+00:00
-- url     : https://prove2.me/theorems/7940eb4d-39f2-5286-9e27-4810a71c2b26
-- title:
--   Balanced skew partitions pass to the complement
-- statement:
--   Let $G$ be a finite graph. If the complement $\overline G$ admits a balanced skew partition, then so does $G$.
--
--   Recall that a skew partition $(A,B)$ of $G$ is a partition of $V(G)$ with $G[A]$ disconnected and $\overline G[B]$ disconnected; it is balanced if every induced path of odd length with nonadjacent ends in $B$ and interior in $A$ is absent, and every induced antipath of odd length with adjacent ends in $A$ and interior in $B$ is absent. If $(A,B)$ is a balanced skew partition of $\overline G$, then $(B,A)$ is a balanced skew partition of $G$; CRST use this symmetry throughout ("by taking complements").
--
--   **Formalization Note.** Uses the mission's `StrongPerfectGraph.Main.AdmitsBalancedSkewPartition`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, Section 1, p. 54 (definition of balanced skew partition; the definition is self-complementary)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9

theorem bsp_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : AdmitsBalancedSkewPartition Gᶜ) : AdmitsBalancedSkewPartition G := by sorry

end SPGT.S9
