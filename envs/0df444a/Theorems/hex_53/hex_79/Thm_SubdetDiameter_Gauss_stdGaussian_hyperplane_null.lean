-- Prove2me | Theorems.hex_53.hex_79.Thm_SubdetDiameter_Gauss_stdGaussian_hyperplane_null
-- name    : SubdetDiameter.Gauss.stdGaussian_hyperplane_null
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.970762+00:00
-- url     : https://prove2.me/theorems/53792cfe-2c53-5c3f-b087-7e4c272da78d
-- title:
--   Hyperplanes through the origin are Gaussian-null
-- statement:
--   Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. For every non-zero $h\in\mathbb R^n$ the hyperplane $\{x:\langle x,h\rangle=0\}$ has $\gamma_n$-measure zero.
--
--   Distinct normal cones of a polytope meet inside such hyperplanes, so this makes the Gaussian measure additive over normal cones.
-- source:
--   Standard fact; used for the statement 'No two distinct normal cones share an interior point', Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 2

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem stdGaussian_hyperplane_null (n : ℕ) (h : EuclideanSpace ℝ (Fin n)) (hh : h ≠ 0) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | ⟪x, h⟫ = 0} = 0 := by sorry

end SubdetDiameter.Gauss
