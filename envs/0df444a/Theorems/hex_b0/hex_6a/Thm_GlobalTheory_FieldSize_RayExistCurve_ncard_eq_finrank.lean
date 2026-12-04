-- Prove2me | Theorems.hex_b0.hex_6a.Thm_GlobalTheory_FieldSize_RayExistCurve_ncard_eq_finrank
-- name    : GlobalTheory.FieldSize.RayExistCurve.ncard_eq_finrank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:14.95755+00:00
-- url     : https://prove2.me/theorems/b06af2a1-a636-5b49-914b-9339e585166e
-- title:
--   Ray Exist Curve: ncard eq finrank
-- statement:
--   The Ray Exist Curve construction uses the ncard eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L100-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayField.lean#L100-L150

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

theorem GlobalTheory.FieldSize.RayExistCurve.ncard_eq_finrank [IsTotallyComplex K] (h2 : Module.finrank ℚ K = 2) (hD : discr K = -d) (φ : K →+* ℂ)
    {n : ℕ} (hn : 3 ≤ n) (R : Type) [Field R] [NumberField R] [Algebra K R] [IsAbelianGalois K R]
    (hR : IsRay R (Ideal.span {(n : 𝓞 K)})) {p : ℕ} (hp : p.Prime) {c c' : 𝓞 K}
    (hnorm : ‖φ (1 + n * c' : 𝓞 K)‖ = ‖φ (1 + n * c : 𝓞 K)‖) (hmul : (1 + n * c) * (1 + n * c') = (p : 𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 R) | ((p : ℕ) : 𝓞 R) ∈ v.asIdeal}.ncard = Module.finrank ℚ R := by sorry
