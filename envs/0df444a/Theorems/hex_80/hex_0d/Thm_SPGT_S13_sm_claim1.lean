-- Prove2me | Theorems.hex_80.hex_0d.Thm_SPGT_S13_sm_claim1
-- name    : SPGT.S13.sm_claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:32.122733+00:00
-- url     : https://prove2.me/theorems/800de89e-eb40-53b2-8f30-5675f60525ee
-- title:
--   CRST 13.4, claim (1): attachments of components of $H$
-- statement:
--   Let $G$ be a Berge graph and let $K=(S=(A,C,B),\,a_0\text{-}R_0\text{-}b_0)$ be a staircase in $G$ (a step-connected strip $S$ with a banister $R_0$ of length at least $3$). A *left-star* is a vertex outside $V(S)=A\cup B\cup C$ complete to $A$ and anticomplete to $B\cup C$; a *right-star* is defined symmetrically. Write $A_0$, $B_0$ for the sets of left- and right-stars, $N$ for the set of vertices outside $V(S)$ that are complete to $A\cup B$, and $H=G\setminus(V(S)\cup A_0\cup B_0\cup N)$.
--
--   Assume $G$ has no appearance of $K_4$, no even prism, no 1-breaker, no 3-breaker and no balanced skew partition, and $K$ is strongly maximal. Let $F$ be a component of $H$ (formally: a connected set of vertices of $H$ containing every vertex of $H$ adjacent to it), and let $X$ be its set of attachments in $V(S)\cup A_0\cup B_0$. Then either
--
--   1. $X\cap V(S)=\emptyset$; or
--   2. $X\subseteq V(S)$ (no left- or right-star has a neighbour in $F$), and $X$ meets both $A\cup C$ and $B\cup C$.
--
--   This is claim (1) in the proof of CRST 13.4. It splits the components of $H$ into those attached only to stars (forming $M$) and those attached only to the strip (forming $D$).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 153, proof of 13.4, claim (1).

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

theorem sm_claim1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hK4 : ¬ StrongPerfectGraph.OddPrism.AppearsIn StrongPerfectGraph.OddPrism.K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G)
    (h1 : ¬ StrongPerfectGraph.OddPrism.HasOneBreaker G)
    (h3 : ¬ StrongPerfectGraph.OddPrism.HasThreeBreaker G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (A C B : Set V) (r : List V)
    (hK : StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r)
    (F : Set V)
    (hFH : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B f ∧
      ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B f ∧ ¬ ∀ x ∈ A ∪ B, G.Adj f x)
    (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFcl : ∀ f ∈ F, ∀ w, G.Adj f w → w ∉ A ∪ B ∪ C → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w →
      ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w → ¬ (∀ x ∈ A ∪ B, G.Adj w x) → w ∈ F) :
    (∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s) ∨
    ((∀ f ∈ F, ∀ w, G.Adj f w → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w ∧
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w) ∧
      (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∧ (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s)) := by sorry

end SPGT.S13
