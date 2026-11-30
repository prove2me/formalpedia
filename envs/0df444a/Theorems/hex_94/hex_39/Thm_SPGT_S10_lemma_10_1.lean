-- Prove2me | Theorems.hex_94.hex_39.Thm_SPGT_S10_lemma_10_1
-- name    : SPGT.S10.lemma_10_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:35.984252+00:00
-- url     : https://prove2.me/theorems/9439cdbe-f1b5-556d-abc7-762a7ce306e3
-- title:
--   CRST 10.1: attachments of a connected set to a prism
-- statement:
--   Let $G$ be a Berge graph and let $R_1,R_2,R_3$ be paths $a_i\text{-}R_i\text{-}b_i$ forming a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ (each $R_i$ is an induced path with ends $a_i,b_i$, the paths are disjoint, and the only edges between $V(R_i)$ and $V(R_j)$ for $i\neq j$ are $a_ia_j$ and $b_ib_j$). A set $X$ *saturates* $K$ if it contains at least two vertices of each triangle; a vertex is *major* if its neighbour set saturates $K$. A subset of $V(K)$ is *local* if it lies inside some $V(R_i)$ or inside one of the triangles. For $F\subseteq V(G)\setminus V(K)$, an *attachment* of $F$ is a vertex of $K$ with a neighbour in $F$.
--
--   Let $F\subseteq V(G)\setminus V(K)$ be connected, with no vertex of $F$ major, and suppose the set of attachments of $F$ in $K$ is not local. Then there is an induced path $f_1\text{-}\cdots\text{-}f_n$ ($n\ge1$) in $F$ such that, up to the symmetries of the prism, one of the following holds:
--
--   1. $f_1$ has exactly two neighbours in $V(K)$, which are adjacent vertices of $R_i$, $f_n$ has exactly two neighbours in $V(K)$, which are adjacent vertices of $R_j$ ($i\neq j$), and there are no other edges between $\{f_1,\dots,f_n\}$ and $V(K)$;
--   2. $n\ge2$, $f_1$ is adjacent to $a_1,a_2,a_3$, $f_n$ to $b_1,b_2,b_3$, and there are no other edges between the path and $V(K)$;
--   3. $n\ge2$, $f_1$ is adjacent to $a_i,a_j$, $f_n$ to $b_i,b_j$ ($i\neq j$), and there are no other edges between the path and $V(K)$;
--   4. for some $l$ and $\{i,j\}=\{1,2,3\}\setminus\{l\}$, $f_1$ is adjacent to $a_i,a_j$, $f_n$ has a neighbour in $V(R_l)\setminus\{a_l\}$, and there are no other edges between the path and $V(K)\setminus\{a_l\}$ except edges from $f_n$ into $R_l$ (or the same with the roles of the two triangles exchanged).
--
--   This lemma classifies how a non-local connected piece of the graph can attach to a prism, and is the basic tool of Sections 10–14.
--
--   **Formalization Note** The prism is given as `R : Fin 3 → List V` (`IsPrism` from `SPGT_Core`), with `a i`, `b i` the first and last vertices of `R i`; path lengths are counted in edges, i.e. `(R i).length - 1`. Vocabulary (`IsMajor`, `Saturates`, `IsLocal`, `attach`, `Out1`–`Out4`) is in the definition `SPGT_S10`.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 10, statement 10.1, p. 119

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem lemma_10_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) F)) (hmaj : ∀ v ∈ F, ¬ IsMajor G a b v) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out1 G R f ∨ Out2 G R a b f ∨ Out3 G R a b f ∨ Out4 G R a b f) := by sorry

end SPGT.S10
