-- Prove2me | Theorems.hex_b9.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chartMon_pt
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.chartMon_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:31.050725+00:00
-- url     : https://prove2.me/theorems/b9ad02d1-106b-5217-892b-12e2aca3800b
-- title:
--   Quot Model: chart Mon pt
-- statement:
--   The Quot Model construction uses the chart Mon pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L175-L177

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

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.chartMon_pt (t : Ω) (s : Unit → Fin 2) (a : Unit → ℤ) :
    chartMon (pt t) s a = ![1, t] (s ()) ^ a () := by sorry
