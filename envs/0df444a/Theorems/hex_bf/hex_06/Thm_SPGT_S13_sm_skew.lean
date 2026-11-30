-- Prove2me | Theorems.hex_bf.hex_06.Thm_SPGT_S13_sm_skew
-- name    : SPGT.S13.sm_skew
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:29.940289+00:00
-- url     : https://prove2.me/theorems/bf06ec9d-e3ae-5d24-8e9f-67ae610cb5a2
-- title:
--   CRST 13.4, claim (1): the skew-partition step
-- statement:
--   This is the skew-partition argument inside the proof of claim (1) of CRST 13.4.
--
--   Let $G$ be a Berge graph with no balanced skew partition, let $S=(A,C,B)$ be a step-connected strip in $G$, and suppose some left-star $a_0$ exists (a vertex outside $A\cup B\cup C$, complete to $A$ and anticomplete to $B\cup C$). Let $N$ be the set of vertices outside $A\cup B\cup C$ complete to $A\cup B$. Then there is no nonempty set $F$ of vertices such that
--
--   1. $F$ is disjoint from $A\cup B\cup C$ and contains no left-star and no member of $N$;
--   2. there are no edges between $F$ and $B\cup C$;
--   3. every vertex outside $F$ with a neighbour in $F$ belongs to $A$, is a left-star, or belongs to $N$.
--
--   Indeed, such an $F$ would make $(V(G)\setminus(A\cup A_0\cup N),\,A\cup A_0\cup N)$ a skew partition, which is balanced by CRST 2.6, 2.7 and 4.5.
--
--   This lemma is applied in both orientations of the strip in claim (1), and also in claim (2) to components of $M$ attached only to one side, a case the paper leaves implicit.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 153, proof of 13.4, claim (1) (the paragraph beginning "We assume therefore that X ⊆ A ∪ A0").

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

theorem sm_skew {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (A C B : Set V) (hS : StrongPerfectGraph.OddPrism.IsStepConnected G A C B)
    (a₀ : V) (ha₀ : StrongPerfectGraph.OddPrism.IsLeftStar G A C B a₀)
    (F : Set V) (hFne : F.Nonempty)
    (hFH : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B f ∧
      ¬ ∀ x ∈ A ∪ B, G.Adj f x)
    (hFBC : ∀ f ∈ F, ∀ s ∈ B ∪ C, ¬ G.Adj f s)
    (hFcl : ∀ f ∈ F, ∀ w, G.Adj f w → w ∉ F →
      w ∈ A ∨ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w ∨
        (w ∉ A ∪ B ∪ C ∧ ∀ x ∈ A ∪ B, G.Adj w x)) :
    False := by sorry

end SPGT.S13
