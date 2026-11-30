-- Prove2me | Theorems.hex_80.hex_8b.Thm_SubdetDiameter_Gauss_volume_expansion
-- name    : SubdetDiameter.Gauss.volume_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:05.138051+00:00
-- url     : https://prove2.me/theorems/808b3d0a-c1f6-5bf0-8c6d-6f3ed177f8e9
-- title:
--   Lemma 1 (Gaussian form): volume expansion of the neighbourhood
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Assume every square submatrix of $A$ has determinant at most $\Delta$ in absolute value, $P$ is bounded and $n\ge1$. Let $I$ be a set of vertices of $P$ with $0<\gamma_n(U_I)\le 1/2$, where $U_J=\bigcup_{v\in J}N_P(v)$, and let $\mathcal N(I)$ be the set of vertices outside $I$ adjacent to a vertex of $I$. Then
--
--   $$\gamma_n\big(U_{\mathcal N(I)}\big)\ \ge\ \sqrt{\frac{2}{\pi}}\,\frac{1}{\Delta^2n^{5/2}}\,\gamma_n(U_I).$$
--
--   This is Lemma 1 of the source with the normalized volume $\mathrm{vol}(\cdot\cap B_n)$ of a union of normal cones replaced by its Gaussian measure (both are rotation-invariant measures of cones), and with the same constant. No non-degeneracy assumption is needed.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 3, Lemma 1 (proof on pp. 4-8), Gaussian form

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem volume_expansion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (Δ : ℕ)
    (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hn : 1 ≤ n) (I : Set (EuclideanSpace ℝ (Fin n)))
    (hI : I ⊆ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ I,
      FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal)
    (hhalf : (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ I,
      FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal ≤ 1 / 2) :
    Real.sqrt (2 / Real.pi) / ((Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2)) *
        (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ I,
          FirstOrderOpt.ConvexTheory.normalCone
            (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ SubdetDiameter.Polytope.nbhd
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) I,
        FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal := by sorry

end SubdetDiameter.Gauss
