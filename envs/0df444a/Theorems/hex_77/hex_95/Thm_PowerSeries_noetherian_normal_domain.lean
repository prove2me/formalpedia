-- Prove2me | Theorems.hex_77.hex_95.Thm_PowerSeries_noetherian_normal_domain
-- name    : PowerSeries.noetherian_normal_domain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:28.306652+00:00
-- url     : https://prove2.me/theorems/7795a315-f51a-5d87-8a60-397142a05511
-- title:
--   $R[[t]]$ is a noetherian normal domain
-- statement:
--   If $R$ is a noetherian integrally closed domain, so is $R[[t]]$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.9 (tag 0BI0), p. 82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem PowerSeries.noetherian_normal_domain
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] :
    IsDomain (PowerSeries R) ∧ IsNoetherianRing (PowerSeries R) ∧
      IsIntegrallyClosed (PowerSeries R) := by sorry
