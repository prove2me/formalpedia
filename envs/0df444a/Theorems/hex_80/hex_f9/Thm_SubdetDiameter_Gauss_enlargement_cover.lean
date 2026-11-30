-- Prove2me | Theorems.hex_80.hex_f9.Thm_SubdetDiameter_Gauss_enlargement_cover
-- name    : SubdetDiameter.Gauss.enlargement_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:46.594857+00:00
-- url     : https://prove2.me/theorems/80f935f9-6dde-4109-a5f1-bbffb5fcac0b
-- title:
--   Points near the normal fan of a vertex set lie near a neighbour's facet or near a codimension-2 face
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. Assume $P$ is bounded, let $I$ be a non-empty set of vertices of $P$, let $U=\bigcup_{v\in I}N_P(v)$ and let $\mathcal N(I)$ be the set of vertices outside $I$ adjacent to a vertex of $I$. Then there is a constant $K>0$ such that for every $\varepsilon>0$ and every point $x$ with $\operatorname{dist}(x,U)<\varepsilon$ one of the following holds:
--
--   1. $x\in U$;
--   2. $x\in N_P(w)$ for some $w\in\mathcal N(I)$ and the open ball $B(x,\varepsilon)$ is not contained in $N_P(w)$;
--   3. there are three distinct vertices $r,v,z$ with $|\langle x,r-v\rangle|\le K\varepsilon$ and $|\langle x,r-z\rangle|\le K\varepsilon$.
--
--   This is the precise form of the observation on p. 5 of the source that the whole dockable surface of $S_I$ is consumed by the neighbours of $I$: points just outside the normal fan of $I$ lie in a thin boundary layer of a neighbour's cone, except near faces of the normal fan of codimension two.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 5, Eq. (6) and the sentence before it

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem enlargement_cover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (I : Set (EuclideanSpace ℝ (Fin n)))
    (hI : I ⊆ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hIne : I.Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin n),
      Metric.infDist x (⋃ v ∈ I, FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v) < ε →
      x ∈ (⋃ v ∈ I, FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v) ∨
      (∃ w ∈ SubdetDiameter.Polytope.nbhd (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) I,
        x ∈ FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) w ∧
        ¬ Metric.ball x ε ⊆ FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) w) ∨
      (∃ r ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        ∃ v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        ∃ z ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        r ≠ v ∧ r ≠ z ∧ v ≠ z ∧ |⟪x, r - v⟫| ≤ K * ε ∧ |⟪x, r - z⟫| ≤ K * ε) := by sorry

end SubdetDiameter.Gauss
