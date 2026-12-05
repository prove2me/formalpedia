-- Prove2me | Theorems.hex_7d.hex_24.Thm_WeilConjectures_Etale_finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure
-- name    : WeilConjectures.Etale.finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:31.281821+00:00
-- url     : https://prove2.me/theorems/7d240599-a020-5d41-aaea-33ccb41de55b
-- title:
--   The integral closure of a Dedekind domain in a finite separable extension
-- statement:
--   Let $A$ be a Dedekind domain with fraction field $K$, $L/K$ finite separable and $C$ the integral closure of $A$ in $L$. Then $C$ is finite over $A$ and its localizations at nonzero primes are discrete valuation rings.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 120.18 (tag 09IG), p. 292. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Remark 116.1 (tag 09EM) and Lemma 116.4 (tag 0BRM), p. 342–344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing

theorem WeilConjectures.Etale.finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure
    (A K L C : Type*) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [CommRing C] [IsDomain C] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [Algebra C L] [IsIntegralClosure C A L] [Algebra A C]
    [IsScalarTower A C L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite A C ∧
      ∀ (P : Ideal C) [P.IsPrime], P ≠ ⊥ →
        IsDiscreteValuationRing (Localization.AtPrime P) := by sorry
