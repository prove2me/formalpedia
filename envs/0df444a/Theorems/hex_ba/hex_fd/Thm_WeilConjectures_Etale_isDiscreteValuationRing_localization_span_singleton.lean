-- Prove2me | Theorems.hex_ba.hex_fd.Thm_WeilConjectures_Etale_isDiscreteValuationRing_localization_span_singleton
-- name    : WeilConjectures.Etale.isDiscreteValuationRing_localization_span_singleton
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:21.186164+00:00
-- url     : https://prove2.me/theorems/bafdaa32-b9a1-53af-b873-2ae55274d8df
-- title:
--   Localization at a principal prime is a discrete valuation ring
-- statement:
--   Let $R$ be a noetherian domain and $\varpi\neq0$ with $(\varpi)$ prime. Then $R_{(\varpi)}$ is a discrete valuation ring with uniformizer $\varpi$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 119.7 (tag 00PD), p. 285. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.isDiscreteValuationRing_localization_span_singleton {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (ϖ : R) (h0 : ϖ ≠ 0) [hprime : (Ideal.span {ϖ}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {ϖ})) ∧
      Irreducible (algebraMap R (Localization.AtPrime (Ideal.span {ϖ})) ϖ) := by sorry
