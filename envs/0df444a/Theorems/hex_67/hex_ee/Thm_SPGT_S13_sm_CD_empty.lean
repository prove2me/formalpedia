-- Prove2me | Theorems.hex_67.hex_ee.Thm_SPGT_S13_sm_CD_empty
-- name    : SPGT.S13.sm_CD_empty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:48.512554+00:00
-- url     : https://prove2.me/theorems/67ee14e8-893f-59b6-a596-a0792dcb710a
-- title:
--   CRST 13.4, claim (3): $C\cup D=\emptyset$
-- statement:
--   Let $G$ be a Berge graph and let $K=(S=(A,C,B),\,a_0\text{-}R_0\text{-}b_0)$ be a staircase in $G$ (a step-connected strip $S$ with a banister $R_0$ of length at least $3$). A *left-star* is a vertex outside $V(S)=A\cup B\cup C$ complete to $A$ and anticomplete to $B\cup C$; a *right-star* is defined symmetrically. Write $A_0$, $B_0$ for the sets of left- and right-stars, $N$ for the set of vertices outside $V(S)$ that are complete to $A\cup B$, and $H=G\setminus(V(S)\cup A_0\cup B_0\cup N)$.
--
--   Assume $G$ has no even prism and no balanced skew partition, $K$ is strongly maximal, claim (1) of CRST 13.4 holds for every component of $H$ (as in claim (2)), and $N\neq\emptyset$. Then
--
--   1. $C=\emptyset$; and
--   2. no vertex of $H$ has a neighbour in $V(S)$; that is, the set $D$ of vertices of components of $H$ attached to $V(S)$ is empty.
--
--   This is claim (3) in the proof of CRST 13.4. Together with claims (1) and (2) it shows that $(A,B)$ is an M-join (proper homogeneous pair) of $G$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 153, proof of 13.4, claim (3).

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_a3.hex_73.Def_StrongPerfectGraph_OddPrism_IsThreeBreaker

namespace SPGT.S13

theorem sm_CD_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (A C B : Set V) (r : List V)
    (hK : StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r)
    (hc1 : ∀ F : Set V,
      (∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B f ∧
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B f ∧ ¬ ∀ x ∈ A ∪ B, G.Adj f x) →
      StrongPerfectGraph.Main.IsConnectedSet G F →
      (∀ f ∈ F, ∀ w, G.Adj f w → w ∉ A ∪ B ∪ C → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w →
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w → ¬ (∀ x ∈ A ∪ B, G.Adj w x) → w ∈ F) →
      (∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s) ∨
      ((∀ f ∈ F, ∀ w, G.Adj f w → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w ∧
          ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w) ∧
        (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∧ (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s)))
    (hN : ∃ v, v ∉ A ∪ B ∪ C ∧ ∀ x ∈ A ∪ B, G.Adj v x) :
    C = ∅ ∧
      ∀ v, v ∉ A ∪ B ∪ C → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B v →
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B v → ¬ (∀ x ∈ A ∪ B, G.Adj v x) →
        ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj v s := by sorry

end SPGT.S13
