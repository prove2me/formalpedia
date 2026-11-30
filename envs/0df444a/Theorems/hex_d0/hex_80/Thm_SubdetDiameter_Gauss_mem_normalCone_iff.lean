-- Prove2me | Theorems.hex_d0.hex_80.Thm_SubdetDiameter_Gauss_mem_normalCone_iff
-- name    : SubdetDiameter.Gauss.mem_normalCone_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:54.483699+00:00
-- url     : https://prove2.me/theorems/d080e373-879b-5028-8dd3-e8cda41372a3
-- title:
--   Membership in a normal cone of a polytope is tested on the vertices
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. If $P$ is bounded and $v\in P$, then $c\in N_P(v)$ if and only if $\langle c,w\rangle\le\langle c,v\rangle$ for every vertex $w$ of $P$.
--
--   Since a polytope is the convex hull of its vertices, optimality of $v$ for the objective $c$ only needs to be checked against the vertices. This is the form in which normal cones are compared in the volume-expansion argument.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 2 (normal cones of vertices)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem mem_normalCone_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)
    (c : EuclideanSpace ℝ (Fin n)) :
    c ∈ FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v ↔
      ∀ w ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        ⟪c, w⟫ ≤ ⟪c, v⟫ := by sorry

end SubdetDiameter.Gauss
