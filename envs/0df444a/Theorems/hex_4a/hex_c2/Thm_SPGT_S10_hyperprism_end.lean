-- Prove2me | Theorems.hex_4a.hex_c2.Thm_SPGT_S10_hyperprism_end
-- name    : SPGT.S10.hyperprism_end
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:35.899885+00:00
-- url     : https://prove2.me/theorems/4ac27076-203d-5653-a014-856a4488b59d
-- title:
--   CRST 10.6 final step: a hyperprism with local attachments
-- statement:
--   Let $G$ be a Berge graph and let $A_i,C_i,B_i$ ($i=1,2,3$) be a hyperprism in $G$ (see the definition `SPGT_S10`: nine nonempty pairwise disjoint sets, $S_i=A_i\cup C_i\cup B_i$, $A_i$ complete to $A_j$ and $B_i$ complete to $B_j$ with no other edges between $S_i$ and $S_j$ for $i\ne j$, every vertex of $S_i$ on a path from $A_i$ to $B_i$ with interior in $C_i$, and some such path from $A_1$ to $B_1$ even). Let $H$ be the union of the nine sets, and suppose that for every connected set $F\subseteq V(G)\setminus H$, the set of vertices of $H$ with a neighbour in $F$ lies in some $S_i$, in $A_1\cup A_2\cup A_3$, or in $B_1\cup B_2\cup B_3$. Then
--   $$G \text{ is an even prism with } |V(G)|=9,\quad\text{or } G \text{ admits a proper 2-join},\quad\text{or } G \text{ admits a balanced skew partition}.$$
--
--   This is the concluding argument of the proof of the even prism theorem 10.6.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 10, end of the proof of 10.6, p. 127

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem hyperprism_end {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (A C B : Fin 3 → Set V) (hH : IsHyperprism G A C B)
    (hloc : ∀ F : Set V, IsConnectedSet G F → (∀ v ∈ F, v ∉ hpV A C B) →
      HLocal A C B (attach G (hpV A C B) F)) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT.S10
