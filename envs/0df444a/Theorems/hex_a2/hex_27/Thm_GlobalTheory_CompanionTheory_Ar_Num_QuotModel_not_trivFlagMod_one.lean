-- Prove2me | Theorems.hex_a2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_not_trivFlagMod_one
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.not_trivFlagMod_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:46:36.584632+00:00
-- url     : https://prove2.me/theorems/a22722ab-2a0f-5192-b230-1a1420b8d57b
-- title:
--   Quot Model: not triv Flag Mod one
-- statement:
--   The Quot Model construction uses the not triv Flag Mod one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L282-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L282-L323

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

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.not_trivFlagMod_one {ϖ : o} (hϖ : ¬ IsUnit ϖ) {t : Ω} (ht0 : t ≠ 0)
    (ht : Function.Injective (aeval (R := o) t)) (ht' : Function.Injective (aeval (R := o) t⁻¹))
    {N : ℕ} (b : Fin (N + 1) → Unit → ℤ) (hb : b 0 () = 1) :
    ¬ TrivFlagMod o ϖ (pt t) (N + 1) b := by sorry
