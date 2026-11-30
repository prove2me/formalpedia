-- Prove2me | Theorems.hex_5c.hex_ad.Thm_AlgebraicGeometry_Scheme_exists_finite_etale_units_torsion_model_of_smoothProperCurve
-- name    : AlgebraicGeometry.Scheme.exists_finite_etale_units_torsion_model_of_smoothProperCurve
-- status  : Open
-- author  : @tomasz
-- created : 2026-11-29T07:03:27.475499+00:00
-- url     : https://prove2.me/theorems/5cade237-8898-51ae-87b2-ac055a56f77c
-- title:
--   Finite algebra model of prime Picard torsion on a smooth proper curve
-- statement:
--   For a smooth proper integral curve over an algebraically closed field and its base change to an algebraically closed extension, the prime torsion in the Picard groups is modeled by the points of the same finite algebra over the two fields. The Picard groups are written as first étale cohomology of the sheaf of units.
-- source:
--   Stacks Project, Theorem 59.24.1 and Lemma 59.69.1, https://stacks.math.columbia.edu/tag/03RQ.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponKummerSequence (units)
universe u

theorem AlgebraicGeometry.Scheme.exists_finite_etale_units_torsion_model_of_smoothProperCurve
    (K E : Type u) [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] (φ : K →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r]
    (_ : topologicalKrullDim X = 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (_ : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (p : ℕ) (_ : p.Prime) (_ : (p : K) ≠ 0) :
    letI : Algebra K E := φ.toAlgebra
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Module.Finite K A),
      Nonempty ({x : (units X).H 1 // p • x = 0} ≃ (A →ₐ[K] K)) ∧
      Nonempty ({x : (units T).H 1 // p • x = 0} ≃ (A →ₐ[K] E)) := by sorry
