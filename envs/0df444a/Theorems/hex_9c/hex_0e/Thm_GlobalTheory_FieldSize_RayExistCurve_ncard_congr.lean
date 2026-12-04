-- Prove2me | Theorems.hex_9c.hex_0e.Thm_GlobalTheory_FieldSize_RayExistCurve_ncard_congr
-- name    : GlobalTheory.FieldSize.RayExistCurve.ncard_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:36.233495+00:00
-- url     : https://prove2.me/theorems/9c0ef693-7c83-581c-81d1-32eb7e053a9e
-- title:
--   Ray Exist Curve: ncard congr
-- statement:
--   The Ray Exist Curve construction uses the ncard congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L154-L159

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersSqrtNegThreeModFour
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayFieldStatement
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Definitions.hex_9b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CurveOverOfRayField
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
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.RayExistCurve

theorem GlobalTheory.FieldSize.RayExistCurve.ncard_congr {M R : Type} [Field M] [Field R] [NumberField M] [NumberField R] (e : M ≃+* R) (p : ℕ) :
    {v : HeightOneSpectrum (𝓞 M) | ((p : ℕ) : 𝓞 M) ∈ v.asIdeal}.ncard =
      {v : HeightOneSpectrum (𝓞 R) | ((p : ℕ) : 𝓞 R) ∈ v.asIdeal}.ncard := by sorry
