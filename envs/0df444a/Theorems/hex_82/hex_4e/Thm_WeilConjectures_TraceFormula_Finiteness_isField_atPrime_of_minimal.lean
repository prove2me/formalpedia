-- Prove2me | Theorems.hex_82.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_isField_atPrime_of_minimal
-- name    : WeilConjectures.TraceFormula.Finiteness.isField_atPrime_of_minimal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:37.846459+00:00
-- url     : https://prove2.me/theorems/824e4d86-c0f9-57eb-a4ff-bd292620ee6a
-- title:
--   Localization of a reduced ring at a minimal prime is a field
-- statement:
--   If $R$ is reduced and $p$ is a minimal prime, then $R_p$ is a field.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IntermediateField
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R]

theorem WeilConjectures.TraceFormula.Finiteness.isField_atPrime_of_minimal [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) : IsField (Localization.AtPrime p) := by sorry
