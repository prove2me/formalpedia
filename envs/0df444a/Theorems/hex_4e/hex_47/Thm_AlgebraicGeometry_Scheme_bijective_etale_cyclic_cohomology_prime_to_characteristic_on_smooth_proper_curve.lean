-- Prove2me | Theorems.hex_4e.hex_47.Thm_AlgebraicGeometry_Scheme_bijective_etale_cyclic_cohomology_prime_to_characteristic_on_smooth_proper_curve
-- name    : AlgebraicGeometry.Scheme.bijective_etale_cyclic_cohomology_prime_to_characteristic_on_smooth_proper_curve
-- status  : Open
-- author  : @tomasz
-- created : 2026-11-28T09:14:18.51569+00:00
-- url     : https://prove2.me/theorems/4e4735e4-6981-4da1-a69e-18dcef1bd6b7
-- title:
--   Prime-to-characteristic étale comparison for smooth proper integral curves
-- statement:
--   Canonical restriction along an extension of algebraically closed fields is bijective in positive-degree small étale cohomology of a smooth integral proper scheme of dimension at most one, with constant cyclic coefficients of invertible prime order.
-- source:
--   Stacks Project, Lemma 59.83.2 and Lemma 59.69.1, https://stacks.math.columbia.edu/tag/03SB.

import Mathlib.Algebra.Field.ZMod
import Definitions.hex_01.hex_72.Def_AlgebraicGeometry_EtaleCohomologyRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem AlgebraicGeometry.Scheme.bijective_etale_cyclic_cohomology_prime_to_characteristic_on_smooth_proper_curve
    (L E : Type u) [Field L] [IsAlgClosed L] [Field E] [IsAlgClosed E] (φ : L →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of L)) [IsProper r] [Smooth r]
    (_ : topologicalKrullDim X ≤ 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (_ : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (N : ℕ) (_ : N.Prime) (_ : (N : L) ≠ 0) (q : ℕ) :
    Function.Bijective (PhilipponEtalePrimeTorsionComparison.restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod N)))) (q + 1)) := by sorry
