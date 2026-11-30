-- Prove2me | Theorems.hex_b5.hex_1d.Thm_SPGT_S13F_claim_12_4_3
-- name    : SPGT.S13F.claim_12_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:49:01.105148+00:00
-- url     : https://prove2.me/theorems/b51de9a6-912f-5030-934e-b62646ee044b
-- title:
--   CRST 12.4, claim (3): major vertices are in $Q$ or $Q$-complete
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism and no 1-breaker. Let $(K,Q)$ be a 2-breaker in $G$, where $K=(S,\,a_0\text{-}R_0\text{-}b_0)$ is a strongly maximal staircase with strip $S=(A,C,B)$ and banister $R_0$ from $a_0$ to $b_0$, and $Q\subseteq V(G)\setminus V(K)$ is anticonnected; some vertex of $A$, some vertex of $B$ and some vertex of $R_0$ are $Q$-complete, while $a_0,b_0$ are not. Assume moreover that $Q$ is maximal for $K$: every 2-breaker $(K,Q')$ with $Q\subseteq Q'$ has $Q'=Q$. Then every vertex $v$ that is major with respect to $K$ (it lies outside $V(K)$ and has neighbours in $A$, in $B$ and in $V(R_0)$) either belongs to $Q$ or is complete to $Q$.
--
--   This is claim (3) in the proof of 12.4 of CRST.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 12, proof of 12.4, pp. 140-142, claim (3)

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes

open StrongPerfectGraph.OddPrism

namespace SPGT.S13F

theorem claim_12_4_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q)
    (hmax : ∀ Q' : Set V, IsTwoBreaker G A C B r Q' → Q ⊆ Q' → Q' ⊆ Q) :
    ∀ v, IsMajor G A C B r v → v ∈ Q ∨ ∀ q ∈ Q, G.Adj v q := by sorry

end SPGT.S13F
