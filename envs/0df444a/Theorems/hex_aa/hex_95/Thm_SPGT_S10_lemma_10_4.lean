-- Prove2me | Theorems.hex_aa.hex_95.Thm_SPGT_S10_lemma_10_4
-- name    : SPGT.S10.lemma_10_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:36.15673+00:00
-- url     : https://prove2.me/theorems/aa956e4b-b68e-5a7f-9c5c-510ae5a29fb0
-- title:
--   CRST 10.4: non-local attachments avoiding one rung
-- statement:
--   Let $G$ be a Berge graph and let $R_1,R_2,R_3$ be paths $a_i\text{-}R_i\text{-}b_i$ forming a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ (each $R_i$ is an induced path with ends $a_i,b_i$, the paths are disjoint, and the only edges between $V(R_i)$ and $V(R_j)$ for $i\neq j$ are $a_ia_j$ and $b_ib_j$). A set $X$ *saturates* $K$ if it contains at least two vertices of each triangle; a vertex is *major* if its neighbour set saturates $K$. A subset of $V(K)$ is *local* if it lies inside some $V(R_i)$ or inside one of the triangles. For $F\subseteq V(G)\setminus V(K)$, an *attachment* of $F$ is a vertex of $K$ with a neighbour in $F$.
--
--   Assume there is no nondegenerate appearance of $K_4$ in $G$. Let $F\subseteq V(G)\setminus V(K)$ be connected, such that if the prism is even (all $R_i$ of even length) then no vertex of $F$ is major. Suppose the set of attachments of $F$ in $K$ is not local, but contains no vertex of $R_l$. Then $|F|\ge2$ and the set of attachments of $F$ in $K$ is exactly
--   $$\{a_i,b_i : i\neq l\}.$$
--
--   **Formalization Note** The prism is given as `R : Fin 3 → List V` (`IsPrism` from `SPGT_Core`), with `a i`, `b i` the first and last vertices of `R i`; path lengths are counted in edges, i.e. `(R i).length - 1`. Vocabulary (`IsMajor`, `Saturates`, `IsLocal`, `attach`, `Out1`–`Out4`) is in the definition `SPGT_S10`.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 10, statement 10.4, pp. 122-123

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem lemma_10_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G)
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hmaj : (∀ i, Even ((R i).length - 1)) → ∀ v ∈ F, ¬ IsMajor G a b v)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) F)) (l : Fin 3)
    (hl : ∀ x ∈ attach G (pverts R) F, x ∉ R l) :
    2 ≤ F.ncard ∧ attach G (pverts R) F = {v | ∃ i, i ≠ l ∧ (v = a i ∨ v = b i)} := by sorry

end SPGT.S10
