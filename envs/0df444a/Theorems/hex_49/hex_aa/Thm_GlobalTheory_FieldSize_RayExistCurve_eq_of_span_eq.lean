-- Prove2me | Theorems.hex_49.hex_aa.Thm_GlobalTheory_FieldSize_RayExistCurve_eq_of_span_eq
-- name    : GlobalTheory.FieldSize.RayExistCurve.eq_of_span_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:10.715238+00:00
-- url     : https://prove2.me/theorems/49aa9b18-99f5-5374-ac43-f923b2536c85
-- title:
--   Ray Exist Curve: eq of span eq
-- statement:
--   The Ray Exist Curve construction uses the eq of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L66-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L66-L98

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
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem GlobalTheory.FieldSize.RayExistCurve.eq_of_span_eq (h2 : Module.finrank ℚ K = 2) (hD : discr K = -d) (φ : K →+* ℂ) {n : ℕ} (hn : 3 ≤ n)
    {c c' : 𝓞 K} (h0 : (1 + n * c : 𝓞 K) ≠ 0) (hnorm : ‖φ (1 + n * c' : 𝓞 K)‖ = ‖φ (1 + n * c : 𝓞 K)‖)
    (h : Ideal.span {1 + n * c} = Ideal.span {(1 + n * c' : 𝓞 K)}) : (1 + n * c : 𝓞 K) = 1 + n * c' := by sorry
