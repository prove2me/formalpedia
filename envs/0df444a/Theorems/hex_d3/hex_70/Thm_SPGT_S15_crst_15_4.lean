-- Prove2me | Theorems.hex_d3.hex_70.Thm_SPGT_S15_crst_15_4
-- name    : SPGT.S15.crst_15_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:03.070385+00:00
-- url     : https://prove2.me/theorems/d3707ac6-d3b4-55ce-b297-e92aba6896b4
-- title:
--   CRST 15.4: a path whose ends see an antipath between consecutive vertices
-- statement:
--   Let $G\in\mathcal F_6$, that is, $G$ is Berge, $K_4$ appears in neither $G$ nor $\overline G$, neither $G$ nor $\overline G$ contains a long prism, and $G$ contains no double diamond.
--
--   Let $p_1\text{-}p_2\text{-}\cdots\text{-}p_m$ be an induced path of $G$, let $2\le s\le m-2$, and let $p_s\text{-}q_1\text{-}\cdots\text{-}q_n\text{-}p_{s+1}$ be an antipath (an induced path of $\overline G$) with $n\ge 2$. Suppose that both ends $p_1$ and $p_m$ are adjacent to every one of $q_1,\dots,q_n$. Then
--
--   $$n \text{ is even} \quad\text{and}\quad m=4.$$
--
--   This is the $\mathcal F_6$ strengthening of CRST 3.2; it is used in the proof of 15.6.
--
--   **Formalization Note** The path is a list `P` (indices from $0$, so the paper's $p_s,p_{s+1}$ are `P[s]`, `P[s+1]` with $1\le s$ and $s+3\le m$); the antipath is the list `u :: (Q ++ [w])` with interior `Q` of length $n$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Mathematics 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, Section 15, statement 15.4 (p. 164)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.S15

theorem crst_15_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : SPGT.F6 G)
    (P : List V) (hP : IsInducedPath G P) (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s + 3 ≤ P.length)
    (u w : V) (hu : P[s]? = some u) (hw : P[s + 1]? = some w) (Q : List V)
    (hQ : IsInducedPath Gᶜ (u :: (Q ++ [w]))) (hQ2 : 2 ≤ Q.length)
    (hends : ∀ q ∈ Q, ∀ v, (P.head? = some v ∨ P.getLast? = some v) → G.Adj v q) :
    Even Q.length ∧ P.length = 4 := by sorry

end SPGT.S15
