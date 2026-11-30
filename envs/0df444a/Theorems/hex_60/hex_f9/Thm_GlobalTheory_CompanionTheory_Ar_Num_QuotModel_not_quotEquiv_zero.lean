-- Prove2me | Theorems.hex_60.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_not_quotEquiv_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.not_quotEquiv_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:46:40.96106+00:00
-- url     : https://prove2.me/theorems/60f94b36-99dc-5a93-b9e7-c0560263be88
-- title:
--   Quot Model: not quot Equiv zero
-- statement:
--   The Quot Model construction uses the not quot Equiv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L351-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L351-L360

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
open Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.not_quotEquiv_zero {ϖ : o} (hϖ : ¬ IsUnit ϖ) {t : Ω}
    (ht : Function.Injective (aeval (R := o) t)) (B : (Unit → Fin 2) → AddSubgroup Ω) :
    ¬ QuotEquiv o (pt t) (lineFam o (pt t) 1 0) (lineFam o (pt t) (algebraMap o Ω ϖ * 1) 0) B B := by sorry
