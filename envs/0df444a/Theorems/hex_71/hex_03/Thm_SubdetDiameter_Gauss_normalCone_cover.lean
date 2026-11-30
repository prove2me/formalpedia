-- Prove2me | Theorems.hex_71.hex_03.Thm_SubdetDiameter_Gauss_normalCone_cover
-- name    : SubdetDiameter.Gauss.normalCone_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:03.886265+00:00
-- url     : https://prove2.me/theorems/710314f8-863e-5c45-b9da-535cb742c8fe
-- title:
--   The normal cones of the vertices of a non-empty polytope cover $\mathbb R^n$
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. If $P$ is bounded and non-empty, then every $c\in\mathbb R^n$ lies in the normal cone of some vertex $v$ of $P$:
--
--   $$\mathbb R^n=\bigcup_{v \text{ vertex of } P} N_P(v).$$
--
--   This is the statement on p. 2 of the source that for a polytope the union of the normal cones of its vertices is the whole space: the linear program $\max\{c^Tx : x\in P\}$ attains its optimum at a vertex.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 2 (normal cones of a polytope cover R^n)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem normalCone_cover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hne : (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b).Nonempty)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
      c ∈ FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v := by sorry

end SubdetDiameter.Gauss
