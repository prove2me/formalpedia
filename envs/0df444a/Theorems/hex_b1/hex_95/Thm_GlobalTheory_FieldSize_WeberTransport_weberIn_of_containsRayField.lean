-- Prove2me | Theorems.hex_b1.hex_95.Thm_GlobalTheory_FieldSize_WeberTransport_weberIn_of_containsRayField
-- name    : GlobalTheory.FieldSize.WeberTransport.weberIn_of_containsRayField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:37:39.036514+00:00
-- url     : https://prove2.me/theorems/b195012e-1076-5488-b101-beb69f483b9e
-- title:
--   Weber Transport: weber In of contains Ray Field
-- statement:
--   The Weber Transport construction uses the weber In of contains Ray Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesMemOfContainsRayField.lean#L49-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesMemOfContainsRayField.lean#L49-L109

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersSqrtNegThreeModFour
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Definitions.hex_26.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetOfContainsRayFiStatement
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesMemOfContainsRayField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.WeberTransport

theorem GlobalTheory.FieldSize.WeberTransport.weberIn_of_containsRayField : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L) (ψ : L →+* ℂ), Module.finrank ℚ K = 2 → (∃ a : K, a ^ 2 = -(H.d : K)) → ∀ n : ℕ, 3 ≤ n → GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField φ n → GlobalTheory.FinalJoin.WeberIn H ψ.toRatAlgHom.fieldRange n ∧ H.rt0 ∈ ψ.toRatAlgHom.fieldRange := by sorry
