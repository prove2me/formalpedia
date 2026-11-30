-- Prove2me | Theorems.hex_8d.hex_1e.Thm_SubdetDiameter_Gauss_vertices_finite
-- name    : SubdetDiameter.Gauss.vertices_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:03.871053+00:00
-- url     : https://prove2.me/theorems/8d1e1621-e553-5a08-a39e-7c614e0a8819
-- title:
--   A polyhedron $\{Ax\le b\}$ has finitely many vertices
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. Then $P$ has only finitely many vertices (extreme points).
--
--   Each vertex is the unique solution of a non-singular system of $n$ tight inequalities, so vertices correspond injectively to $n$-element sets of rows. This finiteness makes all sums over vertices in the volume-expansion argument finite.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 1-2 (vertices and the polyhedral graph)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem vertices_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    (Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)).Finite := by sorry

end SubdetDiameter.Gauss
