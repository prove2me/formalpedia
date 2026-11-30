-- Prove2me | Theorems.hex_9b.hex_ce.Thm_SPGT_S10_hyperprism_local
-- name    : SPGT.S10.hyperprism_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:29.940736+00:00
-- url     : https://prove2.me/theorems/9bceb715-828f-5b54-bb8a-6960dcaf8561
-- title:
--   CRST 10.6 claim (2): attachments to a maximal hyperprism are local
-- statement:
--   Let $G$ be a Berge graph with no nondegenerate appearance of $K_4$. A *hyperprism* is a collection of nine nonempty sets $A_i,C_i,B_i$ ($i=1,2,3$), pairwise disjoint, such that, writing $S_i=A_i\cup C_i\cup B_i$:
--
--   1. for $i\neq j$, $A_i$ is complete to $A_j$, $B_i$ is complete to $B_j$, and there are no other edges between $S_i$ and $S_j$;
--   2. every vertex of $S_i$ lies on an $i$-rung, i.e. an induced path from $A_i$ to $B_i$ with interior in $C_i$;
--   3. some $1$-rung has even length.
--
--   Let $H$ be the union of the nine sets. A subset of $H$ is *local* if it lies in some $S_i$, in $A=A_1\cup A_2\cup A_3$ or in $B=B_1\cup B_2\cup B_3$. Suppose the hyperprism is maximal, in the sense that no hyperprism has vertex set strictly containing $H$. Then either $G$ admits a balanced skew partition, or for every connected set $F\subseteq V(G)\setminus H$, the set of vertices of $H$ with a neighbour in $F$ is local.
--
--   This is claim (2) of the proof of the even prism theorem 10.6.
--
--   **Formalization Note** The hyperprism is `IsHyperprism G A C B` from the definition `SPGT_S10` (indices $0,1,2$); maximality is stated as: any hyperprism whose vertex set contains $H$ has vertex set contained in $H$.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 10, proof of 10.6, claims (1)-(2), pp. 124-127

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem hyperprism_local {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hnd : ¬ AppearsK4Nondegenerate G) (A C B : Fin 3 → Set V)
    (hH : IsHyperprism G A C B)
    (hmax : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
      hpV A' C' B' ⊆ hpV A C B) :
    AdmitsBalancedSkewPartition G ∨
      ∀ F : Set V, IsConnectedSet G F → (∀ v ∈ F, v ∉ hpV A C B) →
        HLocal A C B (attach G (hpV A C B) F) := by sorry

end SPGT.S10
