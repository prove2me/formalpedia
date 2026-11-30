-- Prove2me | Theorems.hex_bd.hex_be.Thm_SPGT_S13_sm_N_nonempty
-- name    : SPGT.S13.sm_N_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:29.080384+00:00
-- url     : https://prove2.me/theorems/bdbee9c0-e2e9-52f1-be82-035e61493f57
-- title:
--   CRST 13.4, claim (2): $N\neq\emptyset$
-- statement:
--   Let $G$ be a Berge graph and let $K=(S=(A,C,B),\,a_0\text{-}R_0\text{-}b_0)$ be a staircase in $G$ (a step-connected strip $S$ with a banister $R_0$ of length at least $3$). A *left-star* is a vertex outside $V(S)=A\cup B\cup C$ complete to $A$ and anticomplete to $B\cup C$; a *right-star* is defined symmetrically. Write $A_0$, $B_0$ for the sets of left- and right-stars, $N$ for the set of vertices outside $V(S)$ that are complete to $A\cup B$, and $H=G\setminus(V(S)\cup A_0\cup B_0\cup N)$.
--
--   Assume $G$ has no even prism, no balanced skew partition and no proper 2-join, $K$ is strongly maximal, and claim (1) of CRST 13.4 holds for every component $F$ of $H$:
--
--   - either $F$ has no neighbour in $V(S)$,
--   - or no left- or right-star has a neighbour in $F$, and $F$ has neighbours in both $A\cup C$ and $B\cup C$.
--
--   Then
--
--   $$N\neq\emptyset,$$
--
--   that is, some vertex outside $V(S)$ is complete to $A\cup B$.
--
--   This is claim (2) in the proof of CRST 13.4. If $N=\emptyset$, the sets $V(S)\cup D$ and $A_0\cup B_0\cup M$ would essentially give a proper 2-join.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 153, proof of 13.4, claim (2).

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

theorem sm_N_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (h2j : ¬ StrongPerfectGraph.Main.IsProperTwoJoin G)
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
        (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∧ (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s))) :
    ∃ v, v ∉ A ∪ B ∪ C ∧ ∀ x ∈ A ∪ B, G.Adj v x := by sorry

end SPGT.S13
