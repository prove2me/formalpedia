-- Prove2me | Theorems.hex_4a.hex_87.Thm_AlgebraicGeometry_Scheme_exists_compatible_etale_units_degrees_of_smoothProperCurve
-- name    : AlgebraicGeometry.Scheme.exists_compatible_etale_units_degrees_of_smoothProperCurve
-- status  : Open
-- author  : @tomasz
-- created : 2026-11-29T07:03:47.220283+00:00
-- url     : https://prove2.me/theorems/4a87056e-8952-5b45-9b29-6460b0518318
-- title:
--   Degree on Picard groups commutes with algebraically closed field extension
-- statement:
--   Degree on the Picard group of a smooth proper integral curve and its scalar extension to an algebraically closed field is surjective and commutes with pullback. Every degree-zero class is divisible by the chosen invertible prime.
-- source:
--   Stacks Project, Section 44.6 and Lemma 59.69.1, https://stacks.math.columbia.edu/tag/03RQ.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponKummerSequence (units)
universe u

theorem AlgebraicGeometry.Scheme.exists_compatible_etale_units_degrees_of_smoothProperCurve
    (K E : Type u) [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] (φ : K →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r]
    (_ : topologicalKrullDim X = 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (_ : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (p : ℕ) (_ : p.Prime) (_ : (p : K) ≠ 0) :
    ∃ (degreeX : (units X).H 1 →+ ℤ) (degreeT : (units T).H 1 →+ ℤ),
      Function.Surjective degreeX ∧ Function.Surjective degreeT ∧
      (∀ x, degreeX x = 0 → ∃ y, p • y = x) ∧
      (∀ x, degreeT x = 0 → ∃ y, p • y = x) ∧
      ∀ x, degreeT (Sheaf.H.map (PhilipponKummerBaseChange.unitsComparison a) 1
        (PhilipponEtalePrimeTorsionComparison.restrict a (units X) 1 x)) = degreeX x := by sorry
