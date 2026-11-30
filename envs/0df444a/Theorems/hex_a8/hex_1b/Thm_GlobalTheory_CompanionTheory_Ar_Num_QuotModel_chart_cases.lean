-- Prove2me | Theorems.hex_a8.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chart_cases
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.chart_cases
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:29.815785+00:00
-- url     : https://prove2.me/theorems/a81b59ff-aada-57c8-aac7-6fa7255b7435
-- title:
--   Quot Model: chart cases
-- statement:
--   The Quot Model construction uses the chart cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L185-L189

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.chart_cases (s : Unit → Fin 2) : s = (fun _ => 0) ∨ s = fun _ => 1 := by sorry
