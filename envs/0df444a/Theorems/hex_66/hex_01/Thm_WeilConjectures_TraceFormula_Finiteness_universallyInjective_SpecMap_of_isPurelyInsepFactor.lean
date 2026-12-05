-- Prove2me | Theorems.hex_66.hex_01.Thm_WeilConjectures_TraceFormula_Finiteness_universallyInjective_SpecMap_of_isPurelyInsepFactor
-- name    : WeilConjectures.TraceFormula.Finiteness.universallyInjective_SpecMap_of_isPurelyInsepFactor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:55:04.358835+00:00
-- url     : https://prove2.me/theorems/66019b16-0b69-5e17-9567-117a2664b653
-- title:
--   Purely inseparable finite maps are universally injective
-- statement:
--   If $\beta:C\to D$ is a purely inseparable factor, then $\operatorname{Spec}\beta$ is universally injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {C D : CommRingCat.{u}} {β : C ⟶ D}

theorem WeilConjectures.TraceFormula.Finiteness.universallyInjective_SpecMap_of_isPurelyInsepFactor (hβ : IsPurelyInsepFactor β) :
    UniversallyInjective (Spec.map β) := by sorry
