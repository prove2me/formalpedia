-- Prove2me | Theorems.hex_a5.hex_70.Thm_GlobalTheory_FieldSize_RayExistCurve_finrank_adjoin
-- name    : GlobalTheory.FieldSize.RayExistCurve.finrank_adjoin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:43:34.312848+00:00
-- url     : https://prove2.me/theorems/a570b33c-87ae-59ce-8d73-005b4b0905b6
-- title:
--   Ray Exist Curve: finrank adjoin
-- statement:
--   The Ray Exist Curve construction uses the finrank adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L165-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L165-L181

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
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped IntermediateField

theorem GlobalTheory.FieldSize.RayExistCurve.finrank_adjoin {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ^ 2 = -(d : ℂ)) :
    FiniteDimensional ℚ ℚ⟮r⟯ ∧ Module.finrank ℚ ℚ⟮r⟯ = 2 := by sorry
