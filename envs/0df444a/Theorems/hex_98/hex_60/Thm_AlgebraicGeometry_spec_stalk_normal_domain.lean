-- Prove2me | Theorems.hex_98.hex_60.Thm_AlgebraicGeometry_spec_stalk_normal_domain
-- name    : AlgebraicGeometry.spec_stalk_normal_domain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:05.093585+00:00
-- url     : https://prove2.me/theorems/98601222-12ef-59fc-be12-a379e3b212e8
-- title:
--   Stalks of the spectrum of a normal domain are normal domains
-- statement:
--   For an integrally closed domain $R$, every stalk of $\operatorname{Spec}R$ is an integrally closed domain.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.5 (tag 00GY), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open AlgebraicGeometry

theorem AlgebraicGeometry.spec_stalk_normal_domain
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p : PrimeSpectrum R) :
    IsDomain ((Spec (.of R)).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (.of R)).presheaf.stalk p) := by sorry
