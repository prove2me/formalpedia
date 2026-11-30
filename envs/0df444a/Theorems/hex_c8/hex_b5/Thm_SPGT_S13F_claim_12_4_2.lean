-- Prove2me | Theorems.hex_c8.hex_b5.Thm_SPGT_S13F_claim_12_4_2
-- name    : SPGT.S13F.claim_12_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:58.03517+00:00
-- url     : https://prove2.me/theorems/c8b541b2-8106-55a8-b27d-aa35637cd82a
-- title:
--   CRST 12.4, claim (2): every vertex of $A\cup B$ is $Q$-complete
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism and no 1-breaker. Let $(K,Q)$ be a 2-breaker in $G$, where $K=(S,\,a_0\text{-}R_0\text{-}b_0)$ is a strongly maximal staircase with strip $S=(A,C,B)$ and banister $R_0$ from $a_0$ to $b_0$, and $Q\subseteq V(G)\setminus V(K)$ is anticonnected; some vertex of $A$, some vertex of $B$ and some vertex of $R_0$ are $Q$-complete, while $a_0,b_0$ are not. Then every vertex of $A\cup B$ is adjacent to every vertex of $Q$:
--
--   $$\forall x\in A\cup B,\ \forall q\in Q:\ xq\in E(G).$$
--
--   This is claim (2) in the proof of 12.4 of CRST (it includes claim (1): the two subpaths of $R_0$ from its ends to the nearest $Q$-complete vertices are odd and their far ends differ). It is the basic structural fact used by all later claims of 12.4.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 12, proof of 12.4, pp. 140-142, claim (1)-(2)

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes

open StrongPerfectGraph.OddPrism

namespace SPGT.S13F

theorem claim_12_4_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q) :
    ∀ x ∈ A ∪ B, ∀ q ∈ Q, G.Adj x q := by sorry

end SPGT.S13F
