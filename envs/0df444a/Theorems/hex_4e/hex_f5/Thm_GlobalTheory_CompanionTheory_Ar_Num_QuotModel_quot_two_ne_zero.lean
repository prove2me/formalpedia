-- Prove2me | Theorems.hex_4e.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_quot_two_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quot_two_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:28.208533+00:00
-- url     : https://prove2.me/theorems/4ef5df87-8beb-502f-9321-7de71d2b68e6
-- title:
--   Quot Model: quot two ne zero
-- statement:
--   The Quot Model construction uses the quot two ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L382-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L382-L385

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
open Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quot_two_ne_zero (B : (Unit → Fin 2) → AddSubgroup (FractionRing ℤ[X])) :
    ¬ QuotEquiv ℤ (pt genT) (lineFam ℤ (pt genT) 1 0)
      (lineFam ℤ (pt genT) (algebraMap ℤ _ 2 * 1) 0) B B := by sorry
