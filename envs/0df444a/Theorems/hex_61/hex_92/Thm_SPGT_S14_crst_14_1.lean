-- Prove2me | Theorems.hex_61.hex_92.Thm_SPGT_S14_crst_14_1
-- name    : SPGT.S14.crst_14_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:44.048305+00:00
-- url     : https://prove2.me/theorems/61925873-a73a-540b-9b82-fe44387868b9
-- title:
--   CRST 14.1: attachments of a single vertex to a maximal cube
-- statement:
--   Let $G$ be a Berge graph, let $(A,B,C,D)$ be a maximal cube in $G$ forming $K$, let $v\in V(G)\setminus V(K)$, and let $X$ be the set of neighbours of $v$ in $V(K)$. Then either
--
--   1. $X$ is a subset of one of $A\cup B$, $C\cup D$, $A\cup C$, $B\cup D$, and $X\cap(A\cup C)$ is complete to $X\cap(B\cup D)$ ("minor"), or
--   2. $X$ includes one of $A\cup B$, $C\cup D$, $A\cup D$, $B\cup C$, and $(A\cup D)\setminus X$ is anticomplete to $(B\cup C)\setminus X$ ("major").
--
--   The source states this for $G\in F_5$; its proof only uses that $G$ is Berge.
--
--   **Formalization Note.** Cubes, attachments and the minor/major shapes are the definitions of `SPGT_S14_Cube`; $F_5$ and the double diamond are from `SPGT_Core`; proper 2-joins and balanced skew partitions are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 156, Theorem 14.1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem crst_14_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (v : V)
    (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    MinorShape G A B C D (Attach G A B C D {v}) ∨ MajorShape G A B C D (Attach G A B C D {v}) := by
  sorry

end SPGT.S14
