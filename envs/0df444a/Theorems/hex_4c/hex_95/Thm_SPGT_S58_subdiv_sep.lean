-- Prove2me | Theorems.hex_4c.hex_95.Thm_SPGT_S58_subdiv_sep
-- name    : SPGT.S58.subdiv_sep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:19:09.120703+00:00
-- url     : https://prove2.me/theorems/4c952ebf-aafb-418b-8de7-abd880f3b484
-- title:
--   Two-vertex separations of a subdivision of a 3-connected graph
-- statement:
--   Let $J$ be a 3-connected graph and let $H$ be a subdivision of $J$: each vertex $w$ of $J$ is a *branch-vertex* $\varphi(w)$ of $H$, and each edge $uv$ of $J$ is replaced by a track (path) $P_{uv}=(p_0,\dots,p_L)$ of $H$ from $p_0=\varphi(u)$ to $p_L=\varphi(v)$, the *branch* of $uv$ ($P_{vu}$ is its reverse). Branches are internally disjoint, avoid the other branch-vertices in their interiors, and cover all vertices and edges of $H$.
--
--   Let $z_1,z_2$ be vertices of $H$ and let $x,y$ be vertices of $H$ different from $z_1,z_2$. If there is no path from $x$ to $y$ in $H\setminus\{z_1,z_2\}$, then $z_1$ and $z_2$ lie on a common branch $P_{uv}$, say $z_1=p_i$ and $z_2=p_k$ with $i<k$, and one of $x,y$ lies strictly between them on that branch:
--
--   $$x=p_j\ \text{ or }\ y=p_j\qquad\text{for some } i<j<k.$$
--
--   In other words, two vertices can only separate $H$ by cutting off a piece of the interior of a single branch. This is the content of the statement that $H$ is cyclically 3-connected, in the form in which it is used in the proof of 5.7.
--
--   **Formalization Note** Connectivity in $H\setminus\{z_1,z_2\}$ is expressed as the reflexive-transitive closure of adjacency between vertices different from $z_1,z_2$; positions on the branch are list indices of $P_{uv}$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, p. 76, statement 5.5 ("H cyclically 3-connected"), separation form used in the proof of 5.7

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision

open StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem subdiv_sep {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (z₁ z₂ x y : U) (hx : x ≠ z₁ ∧ x ≠ z₂) (hy : y ≠ z₁ ∧ y ≠ z₂)
    (hxy : ¬ Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) x y) :
    ∃ u v, J.Adj u v ∧ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < (P u v).length ∧
      (P u v)[i]? = some z₁ ∧ (P u v)[k]? = some z₂ ∧
      ((P u v)[j]? = some x ∨ (P u v)[j]? = some y) := by sorry

end SPGT.S58
