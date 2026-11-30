-- Prove2me | Theorems.hex_9d.hex_45.Thm_SPGT_S10_lemma_7_4
-- name    : SPGT.S10.lemma_7_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:29.962765+00:00
-- url     : https://prove2.me/theorems/9d45eedd-70a9-553a-b379-5c503f8dc3f3
-- title:
--   CRST 7.4: major vertices survive rung replacement in an even prism
-- statement:
--   Let $G$ be a Berge graph and let $R_1,R_2,R_3$ be paths $a_i\text{-}R_i\text{-}b_i$ forming a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ (each $R_i$ is an induced path with ends $a_i,b_i$, the paths are disjoint, and the only edges between $V(R_i)$ and $V(R_j)$ for $i\neq j$ are $a_ia_j$ and $b_ib_j$). A set $X$ *saturates* $K$ if it contains at least two vertices of each triangle; a vertex is *major* if its neighbour set saturates $K$. A subset of $V(K)$ is *local* if it lies inside some $V(R_i)$ or inside one of the triangles. For $F\subseteq V(G)\setminus V(K)$, an *attachment* of $F$ is a vertex of $K$ with a neighbour in $F$.
--
--   Assume each $R_i$ has even length at least $2$. Let $P'$ be a path from a vertex $a'$ to $b_i$ such that replacing $R_i$ by $P'$ again gives a prism (with triangles $(A\setminus\{a_i\})\cup\{a'\}$ and $B$). If a vertex $y$ is major with respect to $K$, then $y$ has at least two neighbours in the triangle $(A\setminus\{a_i\})\cup\{a'\}$.
--
--   **Formalization Note** The prism is given as `R : Fin 3 → List V` (`IsPrism` from `SPGT_Core`), with `a i`, `b i` the first and last vertices of `R i`; path lengths are counted in edges, i.e. `(R i).length - 1`. Vocabulary (`IsMajor`, `Saturates`, `IsLocal`, `attach`, `Out1`–`Out4`) is in the definition `SPGT_S10`.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 7, statement 7.4, p. 92

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem lemma_7_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (heven : ∀ i, Even ((R i).length - 1) ∧ 3 ≤ (R i).length) (i : Fin 3) (P' : List V)
    (a' : V) (hP'a : P'.head? = some a') (hP'b : P'.getLast? = some (b i))
    (hR' : IsPrism G (Function.update R i P')) (y : V) (hy : IsMajor G a b y) :
    ∃ j k, j ≠ k ∧ G.Adj y (Function.update a i a' j) ∧ G.Adj y (Function.update a i a' k) := by sorry

end SPGT.S10
