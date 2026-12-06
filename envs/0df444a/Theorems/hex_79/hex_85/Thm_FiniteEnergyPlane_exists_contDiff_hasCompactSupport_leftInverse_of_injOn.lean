-- Prove2me | Theorems.hex_79.hex_85.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn
-- name    : FiniteEnergyPlane.exists_contDiff_hasCompactSupport_leftInverse_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:42:14.972224+00:00
-- url     : https://prove2.me/theorems/79853b5d-129b-5467-ac22-7b725ee88d87
-- title:
--   Smooth compactly supported left inverse of an embedded compact piece of a surface
-- statement:
--   Let $E$ be a finite-dimensional real normed space and $e:\mathbb{C}\to E$ a smooth map. Let $K\subset\mathbb{C}$ be compact, such that $e$ is injective on $K$ and the derivative $De(c):\mathbb{C}\to E$ is injective for every $c\in K$.
--
--   Then there is a smooth map $p:E\to\mathbb{C}$ with compact support such that
--   $$p(e(c))=c\qquad\text{for every } c\in K.$$
--
--   Role: a globally defined, compactly supported smooth left inverse of an embedded compact piece of a parametrized surface; it serves to transport vectors near the surface back to the parameter plane with uniform bounds (for instance in charts adapted to a holomorphic disk with boundary on an embedded disk, `FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk`).
--
--   **Formalization Note** Smoothness is `ContDiff ℝ ∞`; compact support is `HasCompactSupport p`; $\mathbb{C}$ is viewed as a real vector space.
-- source:
--   Standard (tubular neighbourhoods of embedded submanifolds); cf. J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Springer 2013, Ch. 6

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Smooth left inverse of an embedded compact piece of a parametrized surface. Let `E` be a
finite-dimensional real normed space and `e : ℂ → E` smooth. Let `K ⊆ ℂ` be compact, with `e`
injective on `K` and `De(c)` injective for every `c ∈ K`. Then there is a smooth `p : E → ℂ` with
compact support such that `p (e c) = c` for every `c ∈ K`. -/
theorem exists_contDiff_hasCompactSupport_leftInverse_of_injOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℂ → E)
    (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (hinj : Set.InjOn e K)
    (hdinj : ∀ c ∈ K, Function.Injective (fderiv ℝ e c)) :
    ∃ p : E → ℂ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ ∀ c ∈ K, p (e c) = c := by
  sorry

end FiniteEnergyPlane
