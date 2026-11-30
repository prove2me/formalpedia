-- Prove2me | Theorems.hex_6f.hex_2b.Thm_SubdetDiameter_Gauss_adj_of_unique_pair
-- name    : SubdetDiameter.Gauss.adj_of_unique_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:04.16949+00:00
-- url     : https://prove2.me/theorems/6f2bbc49-1352-56b2-a921-a06414cd1b73
-- title:
--   Two vertices that are the only maximizers of a common objective are adjacent
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. Assume $P$ is bounded, and let $v\neq w$ be vertices of $P$. If some objective $c$ lies in $N_P(v)\cap N_P(w)$ and no other vertex $z$ of $P$ has $c\in N_P(z)$, then $v$ and $w$ are adjacent: the segment $[v,w]$ is an edge (an extreme subset) of $P$.
--
--   Indeed the set of maximizers of $c$ over $P$ is a face of $P$ whose only vertices are $v$ and $w$, hence equals $[v,w]$. This is the half of the statement on p. 2 of the source that two vertices are adjacent when their normal cones share a facet, in the form needed without any non-degeneracy assumption.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 2 (adjacency and common facets of normal cones)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem adj_of_unique_pair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (v w : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hw : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hvw : v ≠ w) (c : EuclideanSpace ℝ (Fin n))
    (hcv : c ∈ FirstOrderOpt.ConvexTheory.normalCone
      (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)
    (hcw : c ∈ FirstOrderOpt.ConvexTheory.normalCone
      (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) w)
    (huniq : ∀ z ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
      c ∈ FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) z → z = v ∨ z = w) :
    Hirsch.Adj (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v w := by sorry

end SubdetDiameter.Gauss
