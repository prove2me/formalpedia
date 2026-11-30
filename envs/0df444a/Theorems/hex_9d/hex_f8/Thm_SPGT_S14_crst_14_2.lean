-- Prove2me | Theorems.hex_9d.hex_f8.Thm_SPGT_S14_crst_14_2
-- name    : SPGT.S14.crst_14_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:45.918428+00:00
-- url     : https://prove2.me/theorems/9df8168e-b446-5411-afc7-e594a8cd3eb2
-- title:
--   CRST 14.2: attachments of a connected set of minor vertices
-- statement:
--   Let $G\in F_5$, let $(A,B,C,D)$ be a maximal cube in $G$ forming $K$, and let $F\subseteq V(G)\setminus V(K)$ be a connected set of minor vertices (each vertex of $F$ has a neighbour set in $V(K)$ of minor shape). Let $X$ be the set of attachments of $F$ in $V(K)$. Then $X$ is a subset of one of $A\cup B$, $C\cup D$, $A\cup C$, $B\cup D$, and $X\cap(A\cup C)$ is complete to $X\cap(B\cup D)$.
--
--   **Formalization Note.** Cubes, attachments and the minor/major shapes are the definitions of `SPGT_S14_Cube`; $F_5$ and the double diamond are from `SPGT_Core`; proper 2-joins and balanced skew partitions are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 157, Theorem 14.2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem crst_14_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (F : Set V)
    (hFc : IsConnectedSet G F)
    (hF : ∀ f ∈ F, (f ∉ A ∧ f ∉ B ∧ f ∉ C ∧ f ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {f})) :
    MinorShape G A B C D (Attach G A B C D F) := by sorry

end SPGT.S14
