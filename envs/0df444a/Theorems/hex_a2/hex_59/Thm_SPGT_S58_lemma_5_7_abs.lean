-- Prove2me | Theorems.hex_a2.hex_59.Thm_SPGT_S58_lemma_5_7_abs
-- name    : SPGT.S58.lemma_5_7_abs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:46:19.334132+00:00
-- url     : https://prove2.me/theorems/a2592d48-070d-5a0c-8b13-b6eeabd36ab3
-- title:
--   CRST 5.7 (edge sets without even tracks), subdivision form
-- statement:
--   Let $J$ be a 3-connected graph and let $H$ be a bipartite subdivision of $J$: each vertex $w$ of $J$ is a *branch-vertex* $\varphi(w)$ of $H$, and each edge $uv$ of $J$ is replaced by a track (path) $P_{uv}$ of $H$ from $\varphi(u)$ to $\varphi(v)$, the *branch* of $uv$; branches are internally disjoint and cover $H$. Fix a proper 2-colouring of $H$ (vertices of the same colour have the same *biparity*), and write $\delta(c)$ for the set of edges of $H$ at a vertex $c$.
--
--   Let $X\subseteq E(H)$ be such that there is no track in $H$ of even length at least $4$ whose two end-edges are in $X$ and whose other edges are not in $X$. Then one of the following holds:
--
--   1. $X$ saturates $L(H)$: for every vertex $w$ of $J$, at most one edge of $\delta(\varphi(w))$ is not in $X$;
--   2. there is a branch-vertex $b$ with $X\subseteq\delta(b)$;
--   3. there is a branch $B$ with $X\subseteq E(B)$;
--   4. there is a branch $B$ with ends $b_1,b_2$ such that $X\setminus E(B)=\delta(b_1)\setminus E(B)$;
--   5. there is a branch $B$ of odd length with ends $b_1,b_2$ such that $X\setminus E(B)=(\delta(b_1)\cup\delta(b_2))\setminus E(B)$;
--   6. there are vertices $c_1,c_2$ of $H$ of different biparity, not in a common branch, with $X=\delta(c_1)\cup\delta(c_2)$.
--
--   This is the combinatorial core of CRST 5.7, stated directly for the subdivision $H$; it describes how a vertex or a connected set outside a line graph $L(H)$ can attach to it in a Berge graph.
--
--   **Formalization Note** The subdivision is given by the platform's `IsSubdivisionVia J H φ P`; biparity is a colouring `col` with adjacent vertices coloured differently; tracks are vertex lists (`IsTrack`), of length `p.length - 1`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, p. 77, statement 5.7 (first assertion)

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision

open StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_5_7_abs {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X) :
    (∀ w, (H.incidenceSet (φ w) \ X).Subsingleton) ∨
    (∃ b, X ⊆ H.incidenceSet (φ b)) ∨
    (∃ u v, J.Adj u v ∧ X ⊆ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ X \ trackEdges (P u v) = H.incidenceSet (φ u) \ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ Odd ((P u v).length - 1) ∧
      X \ trackEdges (P u v) = (H.incidenceSet (φ u) ∪ H.incidenceSet (φ v)) \ trackEdges (P u v)) ∨
    (∃ c₁ c₂, col c₁ ≠ col c₂ ∧ ¬ (∃ u v, J.Adj u v ∧ c₁ ∈ P u v ∧ c₂ ∈ P u v) ∧
      X = H.incidenceSet c₁ ∪ H.incidenceSet c₂) := by sorry

end SPGT.S58
