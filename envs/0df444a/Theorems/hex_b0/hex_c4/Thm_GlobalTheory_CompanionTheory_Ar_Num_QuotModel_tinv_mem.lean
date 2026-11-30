-- Prove2me | Theorems.hex_b0.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_tinv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.tinv_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:46:34.051035+00:00
-- url     : https://prove2.me/theorems/b0c4fcab-f288-5c37-aca9-69a960f4db6b
-- title:
--   Quot Model: tinv mem
-- statement:
--   The Quot Model construction uses the tinv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L182-L183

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

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.tinv_mem (t : Ω) : t⁻¹ ∈ chartRing o (mseg (pt t)) (fun _ => 1) := by sorry
