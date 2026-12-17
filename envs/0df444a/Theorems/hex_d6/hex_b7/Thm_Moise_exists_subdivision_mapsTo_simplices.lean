-- Prove2me | Theorems.hex_d6.hex_b7.Thm_Moise_exists_subdivision_mapsTo_simplices
-- name    : Moise.exists_subdivision_mapsTo_simplices
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:54:04.482565+00:00
-- url     : https://prove2.me/theorems/d6b78dca-1821-5d9c-a448-f70c9e7460e7
-- title:
--   Pulling back a finite complex along a map affine on simplices
-- statement:
--   Let $K$ be a finite Euclidean complex in $\mathbb{R}^n$ and $L$ a finite Euclidean complex in $\mathbb{R}^m$. Let $F : \mathbb{R}^n \to \mathbb{R}^m$ be a function which is affine on every simplex of $K$ (for each $\sigma \in K$ there is an affine map $A_\sigma$ with $F = A_\sigma$ on $|\sigma|$) and which maps $|K|$ into $|L|$.
--
--   Then there is a finite subdivision $M$ of $K$ such that every simplex of $M$ is mapped by $F$ into a single simplex of $L$: for each $\rho \in M$ there is $\tau \in L$ with $F(|\rho|) \subseteq |\tau|$.
--
--   Geometrically, the sets $|\sigma| \cap A_\sigma^{-1}(|\tau|)$ ($\sigma \in K$, $\tau \in L$) are convex polyhedral cells covering $|K|$ which fit together along common faces; $M$ is a triangulation of this cell decomposition without new vertices in the interiors of lower-dimensional cells.
-- source:
--   C. P. Rourke and B. J. Sanderson, Introduction to Piecewise-Linear Topology, Springer 1972, Chapter 2 (cell complexes and the pull-back of a subdivision under a map linear on simplices, used in the proof of Theorem 2.14); E. E. Moise, Geometric Topology in Dimensions 2 and 3, GTM 47, Chapter 0.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

theorem exists_subdivision_mapsTo_simplices {n m : ℕ}
    (K : EuclideanComplex n) (hK : K.IsFinite)
    (L : EuclideanComplex m) (hL : L.IsFinite)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ σ ∈ K.simplices, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x ∈ σ.carrier, F x = A x)
    (hmaps : ∀ x ∈ K.polyhedron, F x ∈ L.polyhedron) :
    ∃ M : EuclideanComplex n, M.IsFinite ∧ M.IsSubdivision K ∧
      ∀ ρ ∈ M.simplices, ∃ τ ∈ L.simplices, ∀ x ∈ ρ.carrier, F x ∈ τ.carrier := by sorry

end Moise
