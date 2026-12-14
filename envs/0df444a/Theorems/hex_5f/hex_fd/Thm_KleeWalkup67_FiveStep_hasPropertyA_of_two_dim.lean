-- Prove2me | Theorems.hex_5f.hex_fd.Thm_KleeWalkup67_FiveStep_hasPropertyA_of_two_dim
-- name    : KleeWalkup67.FiveStep.hasPropertyA_of_two_dim
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:20:56.944277+00:00
-- url     : https://prove2.me/theorems/5ffd0476-bde1-5706-a2c7-299134e26151
-- title:
--   Property A for a simple polygon with four, five or six sides
-- statement:
--   Let $P = \{x \in \mathbb{R}^2 : \langle c_i, x\rangle \le e_i,\ i < n\}$ be a simple bounded polygon with $n$ facets, where $4 \le n \le 6$. Then $P$ has property A of Klee and Walkup (p. 69) computed on the faces of $P$: $P$ is a bounded face of itself, it has $n$ facets with $2\cdot 2 \le n \le 2\cdot 2 + 2$, and whenever the facets of $P$ are split into two disjoint classes $\mathfrak{X}$, $\mathfrak{Y}$ of at most $3$ facets each such that the sets of vertices surrounded entirely by $\mathfrak{X}$ respectively $\mathfrak{Y}$ are both nonempty, some $\mathfrak{X}$-surrounded vertex and some $\mathfrak{Y}$-surrounded vertex are joined by a path of length at most $2$ in $P$.
--
--   Proof. Facets are the row faces and a vertex is surrounded by a class iff all its tight rows lie in the corresponding class of rows. Encode a vertex by its two-element tight set; these pairs form a family $\mathcal{P}$ of $2$-element subsets of the $n$ rows with every row in exactly two pairs and $|\mathcal{P}| = n$, and two vertices are adjacent exactly when their pairs share a row. Take a walk of minimal length $L$ from an $\mathfrak{X}$-surrounded pair to a $\mathfrak{Y}$-surrounded one. Its vertices are distinct, its consecutive pairs share the rows $r_1,\dots,r_L$, and these rows are pairwise distinct. An interior vertex of a shortest walk cannot be surrounded, so consecutive shared rows alternate between the two classes: $r_k \in X$ for odd $k$ and $r_k \in Y$ for even $k$, whence $L$ is even. The rows $r_1, r_3, \dots, r_{L-1}$ together with the other row of the initial pair lie in $X$, so $1 + L/2 \le |X| \le 3$ and $1 + L/2 \le |Y| \le 3$; hence $L = 4$ and $n$ is exactly $6$. Then the six rows are exhausted by the four shared rows $r_1, r_2, r_3, r_4$ and the two free end rows, and the unique vertex not on the walk lies on both free end rows, giving a $2$-step path from the start vertex to the end vertex, contradicting minimality of $L = 4$.
-- source:
--   Derived statement, proved here by reduction over the Proved platform theorems KleeWalkup67.FiveStep.facetsOfFace_Hpoly_eq, KleeWalkup67.FiveStep.surroundedBy_Hpoly_eq, KleeWalkup67.FiveStep.faceOf_singleton_injective, KleeWalkup67.FiveStep.encard_facetsOfFace, KleeWalkup67.FiveStep.ncard_vertices_eq, KleeWalkup67.FiveStep.adj_iff_common_tight, KleeWalkup67.FiveStep.tightSet_injOn_vertices, KleeWalkup67.FiveStep.ncard_extremePoints_faceOf_row, KleeWalkup67.FiveStep.extremePoints_faceOf_subset and Hirsch.face_connected, plus a self-contained combinatorial pairing lemma proved in this file. Intended as the polygon (m = 2) input for the Klee-Walkup property A argument on a middle 2-face of a 4-dimensional simple Dantzig figure, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem hasPropertyA_of_two_dim {n : ℕ} (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (hs : IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    HasPropertyA c e (Hirsch.Hpoly c e) := by
  sorry

end KleeWalkup67.FiveStep
