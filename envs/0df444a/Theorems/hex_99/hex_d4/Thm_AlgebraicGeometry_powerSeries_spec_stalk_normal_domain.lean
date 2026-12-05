-- Prove2me | Theorems.hex_99.hex_d4.Thm_AlgebraicGeometry_powerSeries_spec_stalk_normal_domain
-- name    : AlgebraicGeometry.powerSeries_spec_stalk_normal_domain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:01.595635+00:00
-- url     : https://prove2.me/theorems/99d47354-b9d7-5db5-97aa-b3d37e31fe25
-- title:
--   Stalks of $\operatorname{Spec}R[[t]]$ are normal domains
-- statement:
--   For a noetherian integrally closed domain $R$, every stalk of $\operatorname{Spec}R[[t]]$ is an integrally closed domain.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.9 (tag 0BI0), p. 82. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.5 (tag 00GY), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open AlgebraicGeometry

theorem AlgebraicGeometry.powerSeries_spec_stalk_normal_domain
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (p : PrimeSpectrum (PowerSeries R)) :
    IsDomain ((Spec (.of (PowerSeries R))).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (.of (PowerSeries R))).presheaf.stalk p) := by sorry
