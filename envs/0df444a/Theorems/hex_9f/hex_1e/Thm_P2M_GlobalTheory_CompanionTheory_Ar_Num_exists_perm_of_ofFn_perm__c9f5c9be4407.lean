-- Prove2me | Theorems.hex_9f.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_exists_perm_of_ofFn_perm__c9f5c9be4407
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_exists_perm_of_ofFn_perm__c9f5c9be4407
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:06.541702+00:00
-- url     : https://prove2.me/theorems/9f1e6de6-9ff1-5efa-9bf6-4f5373222efe
-- title:
--   P2 M Global Theory Companion Theory Ar Num exists perm of of Fn perm  c9f5c9be4407: P2 M Global Theory Companion Theory Ar Num exists perm of of Fn perm  c9f5c9be4407
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num exists perm of of Fn perm  c9f5c9be4407 construction uses the P2 M Global Theory Companion Theory Ar Num exists perm of of Fn perm  c9f5c9be4407 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MassFormulaConjugationAction.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MassFormulaConjugationAction.lean#L72-L74

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_ba.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardCount
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_exists_perm_of_ofFn_perm__c9f5c9be4407 {α : Type} {n : ℕ} (v w : Fin n → α)
    (h : (List.ofFn v).Perm (List.ofFn w)) : ∃ s : Equiv.Perm (Fin n), v = w ∘ s := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«exists_perm_of_ofFn_perm'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_exists_perm_of_ofFn_perm__c9f5c9be4407
