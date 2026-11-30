-- Prove2me | Theorems.hex_54.hex_44.Thm_SPGT_S10_lemma_7_3
-- name    : SPGT.S10.lemma_7_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:36.368209+00:00
-- url     : https://prove2.me/theorems/5444f0b9-01e0-57aa-ac09-84176a8b0d98
-- title:
--   CRST 7.3: anticonnected sets of major vertices on a long prism
-- statement:
--   Let $G$ be a Berge graph and let $R_1,R_2,R_3$ be paths $a_i\text{-}R_i\text{-}b_i$ forming a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ (each $R_i$ is an induced path with ends $a_i,b_i$, the paths are disjoint, and the only edges between $V(R_i)$ and $V(R_j)$ for $i\neq j$ are $a_ia_j$ and $b_ib_j$). A set $X$ *saturates* $K$ if it contains at least two vertices of each triangle; a vertex is *major* if its neighbour set saturates $K$. A subset of $V(K)$ is *local* if it lies inside some $V(R_i)$ or inside one of the triangles. For $F\subseteq V(G)\setminus V(K)$, an *attachment* of $F$ is a vertex of $K$ with a neighbour in $F$.
--
--   Let $Y\subseteq V(G)\setminus V(K)$ be anticonnected (connected in the complement $\overline G$). Assume every $R_i$ has length greater than $1$ and every vertex of $Y$ is major with respect to $K$. Then the set of $Y$-complete vertices saturates $K$: at least two of $a_1,a_2,a_3$ and at least two of $b_1,b_2,b_3$ are adjacent to every vertex of $Y$.
--
--   **Formalization Note** The prism is given as `R : Fin 3 → List V` (`IsPrism` from `SPGT_Core`), with `a i`, `b i` the first and last vertices of `R i`; path lengths are counted in edges, i.e. `(R i).length - 1`. Vocabulary (`IsMajor`, `Saturates`, `IsLocal`, `attach`, `Out1`–`Out4`) is in the definition `SPGT_S10`.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 7, statement 7.3, p. 92

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem lemma_7_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (Y : Set V) (hY : IsConnectedSet Gᶜ Y) (hYK : ∀ v ∈ pverts R, v ∉ Y)
    (hlong : ∀ i, 3 ≤ (R i).length) (hsat : ∀ y ∈ Y, IsMajor G a b y) :
    Saturates a b {x | IsCompleteTo G x Y} := by sorry

end SPGT.S10
