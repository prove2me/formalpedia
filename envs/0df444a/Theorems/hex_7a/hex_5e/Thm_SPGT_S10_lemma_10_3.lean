-- Prove2me | Theorems.hex_7a.hex_5e.Thm_SPGT_S10_lemma_10_3
-- name    : SPGT.S10.lemma_10_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:38.013146+00:00
-- url     : https://prove2.me/theorems/7a5e93ee-bd92-5d57-af64-0668531759eb
-- title:
--   CRST 10.3: tighter attachment lemma for prisms
-- statement:
--   Let $G$ be a Berge graph and let $R_1,R_2,R_3$ be paths $a_i\text{-}R_i\text{-}b_i$ forming a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ (each $R_i$ is an induced path with ends $a_i,b_i$, the paths are disjoint, and the only edges between $V(R_i)$ and $V(R_j)$ for $i\neq j$ are $a_ia_j$ and $b_ib_j$). A set $X$ *saturates* $K$ if it contains at least two vertices of each triangle; a vertex is *major* if its neighbour set saturates $K$. A subset of $V(K)$ is *local* if it lies inside some $V(R_i)$ or inside one of the triangles. For $F\subseteq V(G)\setminus V(K)$, an *attachment* of $F$ is a vertex of $K$ with a neighbour in $F$.
--
--   Assume moreover that there is no nondegenerate appearance of $K_4$ in $G$. Let $F\subseteq V(G)\setminus V(K)$ be connected with no vertex of $F$ major. Let $x_1$ be an attachment of $F$ in the interior of $R_l$, and suppose $F$ has another attachment $x_2\notin V(R_l)$. Then there is an induced path $f_1\text{-}\cdots\text{-}f_n$ in $F$ such that, up to exchanging the triangles $A$ and $B$, $f_1$ is adjacent to the two vertices of $A\setminus\{a_l\}$, $f_n$ has a neighbour in $V(R_l)\setminus\{a_l\}$, and apart from edges from $f_n$ into $R_l$ there are no other edges between $\{f_1,\dots,f_n\}$ and $V(K)\setminus\{a_l\}$.
--
--   **Formalization Note** The prism is given as `R : Fin 3 → List V` (`IsPrism` from `SPGT_Core`), with `a i`, `b i` the first and last vertices of `R i`; path lengths are counted in edges, i.e. `(R i).length - 1`. Vocabulary (`IsMajor`, `Saturates`, `IsLocal`, `attach`, `Out1`–`Out4`) is in the definition `SPGT_S10`.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 10, statement 10.3, pp. 121-122

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem lemma_10_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G)
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hmaj : ∀ v ∈ F, ¬ IsMajor G a b v) (i : Fin 3) (x1 : V)
    (hx1 : x1 ∈ attach G (pverts R) F) (hx1i : x1 ∈ R i) (hx1a : x1 ≠ a i) (hx1b : x1 ≠ b i)
    (x2 : V) (hx2 : x2 ∈ attach G (pverts R) F) (hx2i : x2 ∉ R i) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out4At G R a i f ∨ Out4At G (revP R) b i f) := by sorry

end SPGT.S10
