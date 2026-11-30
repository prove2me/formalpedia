-- Prove2me | Theorems.hex_da.hex_1b.Thm_SPGT_S13F_claim_12_4_4
-- name    : SPGT.S13F.claim_12_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:58.362628+00:00
-- url     : https://prove2.me/theorems/da1b546c-52b0-5b67-97f9-d468c3af7f0b
-- title:
--   CRST 12.4, claim (4): no edge between a non-$Q$-complete left-star and right-star
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism and no 1-breaker. Let $(K,Q)$ be a 2-breaker in $G$, where $K=(S,\,a_0\text{-}R_0\text{-}b_0)$ is a strongly maximal staircase with strip $S=(A,C,B)$ and banister $R_0$ from $a_0$ to $b_0$, and $Q\subseteq V(G)\setminus V(K)$ is anticonnected; some vertex of $A$, some vertex of $B$ and some vertex of $R_0$ are $Q$-complete, while $a_0,b_0$ are not. Then there is no edge $uv$ of $G$ with $u,v\notin Q$ such that $u$ is a left-star and $v$ is a right-star of $S$ (a left-star lies outside $V(S)$, is complete to $A$ and anticomplete to $B\cup C$; a right-star symmetrically) and neither $u$ nor $v$ is $Q$-complete. Equivalently, for every such edge, $u$ or $v$ is complete to $Q$.
--
--   This is claim (4) in the proof of 12.4 of CRST; its proof uses the strong maximality of $K$ (a staircase in the complement $\overline G$).
--
--   **Formalization Note** The hypotheses $u,v\notin Q$ are added; they hold in the only application (claim (5)).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 12, proof of 12.4, pp. 140-142, claim (4)

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes

open StrongPerfectGraph.OddPrism

namespace SPGT.S13F

theorem claim_12_4_4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q) :
    ∀ u v, G.Adj u v → u ∉ Q → v ∉ Q → IsLeftStar G A C B u → IsRightStar G A C B v →
      (∀ q ∈ Q, G.Adj u q) ∨ (∀ q ∈ Q, G.Adj v q) := by sorry

end SPGT.S13F
