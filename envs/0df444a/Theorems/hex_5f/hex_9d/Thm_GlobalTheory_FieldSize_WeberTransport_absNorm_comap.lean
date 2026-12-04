-- Prove2me | Theorems.hex_5f.hex_9d.Thm_GlobalTheory_FieldSize_WeberTransport_absNorm_comap
-- name    : GlobalTheory.FieldSize.WeberTransport.absNorm_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:36.073573+00:00
-- url     : https://prove2.me/theorems/5f9dffd0-71cb-59db-af25-ec701eca35f3
-- title:
--   Weber Transport: abs Norm comap
-- statement:
--   The Weber Transport construction uses the abs Norm comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesMemOfContainsRayField.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesMemOfContainsRayField.lean#L17-L21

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

theorem GlobalTheory.FieldSize.WeberTransport.absNorm_comap {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (e : 𝓞 K ≃+* 𝓞 K')
    (I : Ideal (𝓞 K')) : Ideal.absNorm (I.comap e) = Ideal.absNorm I := by sorry
