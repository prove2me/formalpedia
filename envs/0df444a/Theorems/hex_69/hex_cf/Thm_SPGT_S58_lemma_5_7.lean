-- Prove2me | Theorems.hex_69.hex_cf.Thm_SPGT_S58_lemma_5_7
-- name    : SPGT.S58.lemma_5_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:51.124234+00:00
-- url     : https://prove2.me/theorems/69cf08a7-e990-52b8-87b6-327cad83bf69
-- title:
--   CRST 5.7: edge sets of $H$ with no even track between them
-- statement:
--   Let $J$ be a 3-connected graph and $L(H)$ an appearance of $J$ in a graph $G$; so $H$ is bipartite and cyclically 3-connected, and $E(H)=V(L(H))$. Let $X\subseteq E(H)$ be such that there is no track in $H$ of even length $\ge 4$ whose two end-edges are in $X$ and none of whose other edges is in $X$. Then one of the following holds:
--
--   1. $X$ saturates $L(H)$ (for every branch-vertex $v$, at most one edge of $\delta_H(v)$ is not in $X$);
--   2. there is a branch-vertex $b$ with $X\subseteq\delta_H(b)$;
--   3. there is a branch $B$ with $X\subseteq E(B)$;
--   4. there is a branch $B$ with ends $b_1,b_2$ such that $X\setminus E(B)=\delta(b_1)\setminus E(B)$;
--   5. there is a branch $B$ of odd length with ends $b_1,b_2$ such that $X\setminus E(B)=(\delta(b_1)\cup\delta(b_2))\setminus E(B)$;
--   6. there are vertices $c_1,c_2$ of $H$ of different biparity, not in the same branch, with $X=\delta(c_1)\cup\delta(c_2)$.
--
--   This lemma classifies how a vertex outside an appearance can attach to it, and is used for single vertices in 5.8 and in 8.4.
--
--   **Formalization Note.** Tracks of $H$ of length $k$ are the induced paths of $G$ with $k$ vertices inside $V(L(H))$; branches are the rungs $R_{uv}$ (length $|R_{uv}|$); vertices of $H$ are `IsHVertex` terms with $\delta$ = `HDelta`; biparity is `hcol col` for every admissible colouring `col`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 77-81, 5.7

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_5_7 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (X : Set V)
    (hX : X ⊆ appVerts J R)
    (hno : ∀ Q : List V, IsInducedPath G Q → (∀ z ∈ Q, z ∈ appVerts J R) → Even Q.length →
      4 ≤ Q.length → ∀ a b, Q.head? = some a → Q.getLast? = some b → a ∈ X → b ∈ X →
      ∃ z ∈ Q.tail.dropLast, z ∈ X) :
    Saturates J (appS R) (appN J R) X ∨
    (∃ b, X ⊆ appN J R b) ∨
    (∃ b₁ b₂, J.Adj b₁ b₂ ∧ X ⊆ appS R b₁ b₂) ∨
    (∃ b₁ b₂, J.Adj b₁ b₂ ∧ X \ appS R b₁ b₂ = appN J R b₁ \ appS R b₁ b₂) ∨
    (∃ b₁ b₂, J.Adj b₁ b₂ ∧ Odd (R b₁ b₂).length ∧
      X \ appS R b₁ b₂ = (appN J R b₁ ∪ appN J R b₂) \ appS R b₁ b₂) ∨
    (∃ c₁ c₂, IsHVertex J R c₁ ∧ IsHVertex J R c₂ ∧
      ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b) ∧
      (∀ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) →
        hcol col c₁ ≠ hcol col c₂) ∧
      X = HDelta J R c₁ ∪ HDelta J R c₂) := by sorry

end SPGT.S58
