-- Prove2me | Theorems.hex_4a.hex_80.Thm_Moise_isPLMap_of_affine_on_subdivision_finite
-- name    : Moise.isPLMap_of_affine_on_subdivision_finite
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:54:01.130573+00:00
-- url     : https://prove2.me/theorems/4a8098ad-58de-5fdd-a94a-cff5b0652886
-- title:
--   A map affine on the simplices of a subdivision of a finite complex is piecewise linear
-- statement:
--   Let $K_1$ be a finite Euclidean complex in $\mathbb{R}^n$ and $K_2$ a finite Euclidean complex in $\mathbb{R}^m$, and let $h : |K_1| \to |K_2|$ be a continuous map. Suppose there is a subdivision $L$ of $K_1$ such that $h$ is affine on every simplex of $L$: for each $\rho \in L$ there is an affine map $A_\rho : \mathbb{R}^n \to \mathbb{R}^m$ with $h(x) = A_\rho(x)$ for all $x \in |\rho|$.
--
--   Then $h$ is a piecewise-linear map from $K_1$ to $K_2$: there exist subdivisions $K_1'$ of $K_1$ and $K_2'$ of $K_2$ such that $h : |K_1'| \to |K_2'|$ is simplicial (each simplex of $K_1'$ is mapped affinely, with its vertices sent into the vertex set of a single simplex of $K_2'$).
--
--   This is the classical fact that a map which is linear on the simplices of some finite triangulation becomes simplicial after suitably subdividing both the domain and the range.
-- source:
--   C. P. Rourke and B. J. Sanderson, Introduction to Piecewise-Linear Topology, Springer 1972, Chapter 2 (theorem that a map linear on the simplices of a finite complex is simplicial with respect to suitable subdivisions of domain and range, Theorem 2.14); E. E. Moise, Geometric Topology in Dimensions 2 and 3, GTM 47, Chapter 0 (definition of PL maps).

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

theorem isPLMap_of_affine_on_subdivision_finite {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite)
    (h : K₁.polyhedron → K₂.polyhedron) (hc : Continuous h)
    (L : EuclideanComplex n) (hL : L.IsSubdivision K₁)
    (haff : ∀ ρ ∈ L.simplices, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x : K₁.polyhedron, x.1 ∈ ρ.carrier → (h x : EuclideanSpace ℝ (Fin m)) = A x.1) :
    IsPLMap K₁ K₂ h := by sorry

end Moise
