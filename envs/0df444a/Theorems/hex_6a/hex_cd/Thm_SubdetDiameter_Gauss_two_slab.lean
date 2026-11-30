-- Prove2me | Theorems.hex_6a.hex_cd.Thm_SubdetDiameter_Gauss_two_slab
-- name    : SubdetDiameter.Gauss.two_slab
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.790202+00:00
-- url     : https://prove2.me/theorems/6acd5c81-6e0d-5356-bd08-631edd4d180e
-- title:
--   The intersection of two transversal slabs of width $\delta$ has Gaussian measure $O(\delta^2)$
-- statement:
--   Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Let $h_1,h_2\in\mathbb R^n$ be linearly independent. Then there is a constant $K$ such that for all $\delta\ge0$
--
--   $$\gamma_n\big(\{x : |\langle x,h_1\rangle|\le\delta,\ |\langle x,h_2\rangle|\le\delta\}\big)\ \le\ K\delta^2.$$
--
--   So the $\delta$-neighbourhood of a codimension-two subspace has Gaussian measure $O(\delta^2)$; in the volume-expansion argument these neighbourhoods carry the lower-dimensional faces of the normal fan and are negligible.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 5 (only facets of normal cones contribute to the dockable surface)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem two_slab (n : ℕ) (h₁ h₂ : EuclideanSpace ℝ (Fin n))
    (hli : LinearIndependent ℝ ![h₁, h₂]) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 ≤ δ →
      stdGaussian (EuclideanSpace ℝ (Fin n)) {x | |⟪x, h₁⟫| ≤ δ ∧ |⟪x, h₂⟫| ≤ δ} ≤
        ENNReal.ofReal (K * δ ^ 2) := by sorry

end SubdetDiameter.Gauss
