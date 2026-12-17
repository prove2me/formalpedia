-- Prove2me | Theorems.hex_be.hex_c6.Thm_Moise_isPLMap_comp_finite
-- name    : Moise.isPLMap_comp_finite
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T16:42:03.22249+00:00
-- url     : https://prove2.me/theorems/bec6926f-38fa-501d-9d8c-0149e3cea8a7
-- title:
--   Composition of piecewise-linear maps on finite complexes is piecewise linear
-- statement:
--   Let $K_1, K_2, K_3$ be finite Euclidean complexes in $\mathbb{R}^n, \mathbb{R}^m, \mathbb{R}^k$, respectively. If $f : |K_1| \to |K_2|$ and $g : |K_2| \to |K_3|$ are piecewise-linear maps, then their composition $g \circ f : |K_1| \to |K_3|$ is a piecewise-linear map.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 0.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

theorem isPLMap_comp_finite {n m k : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m) (K₃ : EuclideanComplex k)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite) (h₃ : K₃.IsFinite)
    (f : K₁.polyhedron → K₂.polyhedron) (g : K₂.polyhedron → K₃.polyhedron)
    (hf : IsPLMap K₁ K₂ f) (hg : IsPLMap K₂ K₃ g) :
    IsPLMap K₁ K₃ (g ∘ f) := by sorry

end Moise
