-- Prove2me | Theorems.hex_6d.hex_df.Thm_AlgebraicGeometry_Scheme_exists_compatible_etale_units_degreeMaps_of_smoothProperCurve
-- name    : AlgebraicGeometry.Scheme.exists_compatible_etale_units_degreeMaps_of_smoothProperCurve
-- status  : Proved
-- author  : @tomasz
-- created : 2026-12-02T17:07:06.49814+00:00
-- url     : https://prove2.me/theorems/6ddfb132-6d20-5db3-9b00-e95886bc7823
-- title:
--   The divisor degree on étale Picard groups commutes with field extension
-- statement:
--   Étale Picard groups of a smooth proper integral curve and its extension to an algebraically closed field carry surjective degree maps compatible with the canonical pullback of units.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponKummerSequence (units)
universe u

theorem AlgebraicGeometry.Scheme.exists_compatible_etale_units_degreeMaps_of_smoothProperCurve
    (K E : Type u) [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] (φ : K →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r]
    (_ : topologicalKrullDim X = 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (_ : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r) :
    ∃ (degreeX : (units X).H 1 →+ ℤ) (degreeT : (units T).H 1 →+ ℤ),
      Function.Surjective degreeX ∧ Function.Surjective degreeT ∧
      ∀ x, degreeT (Sheaf.H.map (PhilipponKummerBaseChange.unitsComparison a) 1
        (PhilipponEtalePrimeTorsionComparison.restrict a (units X) 1 x)) = degreeX x := by sorry
