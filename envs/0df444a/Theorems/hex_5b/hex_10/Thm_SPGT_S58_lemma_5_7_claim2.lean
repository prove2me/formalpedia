-- Prove2me | Theorems.hex_5b.hex_10.Thm_SPGT_S58_lemma_5_7_claim2
-- name    : SPGT.S58.lemma_5_7_claim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:19:02.966852+00:00
-- url     : https://prove2.me/theorems/5b101410-3c1d-5551-997c-057329c226db
-- title:
--   CRST 5.7, claim (2): $X$ is covered by one branch
-- statement:
--   Let $J$ be a 3-connected graph and let $H$ be a subdivision of $J$: each vertex $w$ of $J$ is a *branch-vertex* $\varphi(w)$ of $H$, and each edge $uv$ of $J$ is replaced by a track (path) $P_{uv}=(p_0,\dots,p_L)$ of $H$ from $p_0=\varphi(u)$ to $p_L=\varphi(v)$, the *branch* of $uv$ ($P_{vu}$ is its reverse). Branches are internally disjoint, avoid the other branch-vertices in their interiors, and cover all vertices and edges of $H$. Fix a proper 2-colouring of $H$, and let $X\subseteq E(H)$ be such that there is no track of $H$ of even length at least $4$ whose two end-edges are in $X$ and whose other edges are not in $X$.
--
--   Suppose moreover that there is a branch $B$ of $H$ such that every edge in $X$ has at least one end in $V(B)$. Then one of the six outcomes of 5.7 holds:
--
--   1. for every vertex $w$ of $J$, at most one edge of $\delta(\varphi(w))$ is not in $X$;
--   2. there is a branch-vertex $b$ with $X\subseteq\delta(b)$;
--   3. there is a branch $B'$ with $X\subseteq E(B')$;
--   4. there is a branch $B'$ with ends $b_1,b_2$ such that $X\setminus E(B')=\delta(b_1)\setminus E(B')$;
--   5. there is a branch $B'$ of odd length with ends $b_1,b_2$ such that $X\setminus E(B')=(\delta(b_1)\cup\delta(b_2))\setminus E(B')$;
--   6. there are vertices $c_1,c_2$ of different colours, not on a common branch, with $X=\delta(c_1)\cup\delta(c_2)$.
--
--   Here $\delta(c)$ is the set of edges of $H$ at $c$. This is the special case of 5.7 in which the edges of $X$ are concentrated around one branch; it is used in the proof of the general case.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, pp. 78-79, proof of 5.7, statement (2)

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision

open StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_5_7_claim2 {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (hB : ∃ u v, J.Adj u v ∧ ∀ e ∈ X, ∃ z ∈ e, z ∈ P u v) :
    (∀ w, (H.incidenceSet (φ w) \ X).Subsingleton) ∨
    (∃ b, X ⊆ H.incidenceSet (φ b)) ∨
    (∃ u v, J.Adj u v ∧ X ⊆ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ X \ trackEdges (P u v) = H.incidenceSet (φ u) \ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ Odd ((P u v).length - 1) ∧
      X \ trackEdges (P u v) = (H.incidenceSet (φ u) ∪ H.incidenceSet (φ v)) \ trackEdges (P u v)) ∨
    (∃ c₁ c₂, col c₁ ≠ col c₂ ∧ ¬ (∃ u v, J.Adj u v ∧ c₁ ∈ P u v ∧ c₂ ∈ P u v) ∧
      X = H.incidenceSet c₁ ∪ H.incidenceSet c₂) := by sorry

end SPGT.S58
