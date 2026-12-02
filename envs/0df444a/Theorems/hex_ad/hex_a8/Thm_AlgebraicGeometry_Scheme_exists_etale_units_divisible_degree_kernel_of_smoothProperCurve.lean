-- Prove2me | Theorems.hex_ad.hex_a8.Thm_AlgebraicGeometry_Scheme_exists_etale_units_divisible_degree_kernel_of_smoothProperCurve
-- name    : AlgebraicGeometry.Scheme.exists_etale_units_divisible_degree_kernel_of_smoothProperCurve
-- status  : Open
-- author  : @tomasz
-- created : 2026-12-02T17:06:56.773615+00:00
-- url     : https://prove2.me/theorems/ada8441e-25d2-57d4-89a0-419ff4ed901f
-- title:
--   Divisibility of the degree-zero étale Picard group of a smooth proper curve
-- statement:
--   The degree map on the Picard group, expressed as first étale cohomology of units, is surjective and its kernel is divisible by any prime invertible in the base field.
-- source:
--   Stacks Project, Lemma 59.69.1, https://stacks.math.columbia.edu/tag/03RQ.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponKummerSequence (units)
universe u

theorem AlgebraicGeometry.Scheme.exists_etale_units_divisible_degree_kernel_of_smoothProperCurve
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r] (_ : topologicalKrullDim X = 1)
    (p : ℕ) (_ : p.Prime) (_ : (p : K) ≠ 0) :
    ∃ degree : (units X).H 1 →+ ℤ,
      Function.Surjective degree ∧ ∀ x, degree x = 0 → ∃ y, p • y = x := by sorry
