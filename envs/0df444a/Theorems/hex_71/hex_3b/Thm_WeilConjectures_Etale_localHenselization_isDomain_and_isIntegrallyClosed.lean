-- Prove2me | Theorems.hex_71.hex_3b.Thm_WeilConjectures_Etale_localHenselization_isDomain_and_isIntegrallyClosed
-- name    : WeilConjectures.Etale.localHenselization_isDomain_and_isIntegrallyClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:27.947701+00:00
-- url     : https://prove2.me/theorems/713b7dcd-e88c-5436-bb98-8cc47870befd
-- title:
--   The henselization of a normal local domain is a normal domain
-- statement:
--   If $R$ is a local integrally closed domain, so is its henselization.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.6 (tag 06DI), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.localHenselization_isDomain_and_isIntegrallyClosed
    (R : Type u) [instR : CommRing R] [instLocal : IsLocalRing R] [instDomain : IsDomain R] [instNormal : IsIntegrallyClosed R] :
    IsDomain (pairHenselization (maximalIdeal R)) ∧
      IsIntegrallyClosed (pairHenselization (maximalIdeal R)) := by sorry
