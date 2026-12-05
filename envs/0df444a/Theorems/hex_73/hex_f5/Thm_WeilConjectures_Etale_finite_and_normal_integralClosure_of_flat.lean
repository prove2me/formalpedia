-- Prove2me | Theorems.hex_73.hex_f5.Thm_WeilConjectures_Etale_finite_and_normal_integralClosure_of_flat
-- name    : WeilConjectures.Etale.finite_and_normal_integralClosure_of_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:32.213783+00:00
-- url     : https://prove2.me/theorems/73f5092b-69f0-50d9-90b2-83fe13fc1028
-- title:
--   The integral closure of a flat normal algebra with étale generic fibre
-- statement:
--   Let $R$ be a noetherian integrally closed domain with fraction field $K$, $D$ a flat $R$-algebra whose localizations at maximal ideals are integrally closed domains, and $F=(R\setminus0)^{-1}D$ étale over $K$. Then the integral closure of $R$ in $D$ is finite over $R$ and its localizations at primes are integrally closed domains.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemmas 37.12 (tag 034M), 37.13 (tag 037C) and 37.16 (tag 030C), p. 83. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.finite_and_normal_integralClosure_of_flat
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {D : Type*} [CommRing D] [Algebra R D] [Module.Flat R D]
    (hnorm : ∀ (Q : Ideal D) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (F : Type*) [CommRing F] [Algebra D F] [Algebra K F] [Algebra R F] [IsScalarTower R D F]
    [IsScalarTower R K F] [IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors R)) F]
    [Algebra.Etale K F] :
    Module.Finite R (integralClosure R D) ∧
      ∀ (Q : Ideal (integralClosure R D)) [Q.IsPrime],
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by sorry
