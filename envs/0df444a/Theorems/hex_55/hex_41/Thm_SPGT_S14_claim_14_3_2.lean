-- Prove2me | Theorems.hex_55.hex_41.Thm_SPGT_S14_claim_14_3_2
-- name    : SPGT.S14.claim_14_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:29.416249+00:00
-- url     : https://prove2.me/theorems/55410e5c-3666-54e8-a83a-eb42c291752c
-- title:
--   CRST 14.3, claim (2): an anticomponent of the major vertices complete to $A\cup D$ gives a balanced skew partition
-- statement:
--   Let $G\in F_5$ and let $(A,B,C,D)$ be a maximal cube in $G$, forming $K$. A vertex $v\notin V(K)$ is *minor* if its set $X$ of neighbours in $V(K)$ is contained in one of $A\cup B$, $C\cup D$, $A\cup C$, $B\cup D$ with $X\cap(A\cup C)$ complete to $X\cap(B\cup D)$, and *major* if $X$ includes one of $A\cup B$, $C\cup D$, $A\cup D$, $B\cup C$ with $(A\cup D)\setminus X$ anticomplete to $(B\cup C)\setminus X$ (CRST 14.1). Let $Y$ be the set of major vertices and $F$ the set of minor vertices.
--
--   If some anticomponent $Y_1$ of $Y$ (a maximal anticonnected subset of $Y$) is complete to $A\cup D$, then $G$ admits a balanced skew partition.
--
--   This is claim (2) in the proof of CRST 14.3: with $L$ the union of $C$ and the components of $G|F$ having an attachment in $C$, and $M$ the union of $B$ and the other components of $G|F$, the pair $(L\cup M, V(G)\setminus(L\cup M))$ is a skew partition, the pair $(L,Y_1)$ is balanced, and CRST 4.5 applies.
--
--   **Formalization Note.** Anticomponents are components of the complement graph restricted to $Y$ (`IsComponentOf Gᶜ`).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 160–161, proof of Theorem 14.3, claim (2)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem claim_14_3_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (Y1 : Set V)
    (hY1 : IsComponentOf Gᶜ
      {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MajorShape G A B C D (Attach G A B C D {v})} Y1)
    (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.S14
