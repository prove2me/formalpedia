-- Prove2me | Theorems.hex_c0.hex_d8.Thm_GlobalTheory_ThetaWeberRoad_jacobiProduct_of_thetaWeber
-- name    : GlobalTheory.ThetaWeberRoad.jacobiProduct_of_thetaWeber
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T05:52:30.852525+00:00
-- url     : https://prove2.me/theorems/c0d8d8ab-c411-4355-81b7-558edbb4111d
-- title:
--   Theta Weber Road: jacobi Product of theta Weber
-- statement:
--   The Theta Weber Road construction uses the jacobi Product of theta Weber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JacobiProductOfThetaWeber.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JacobiProductOfThetaWeber.lean#L17-L26

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_0c.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaLine
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableOddTheta
import Definitions.hex_0b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JacobiTripleProductTwoVariableThetaStatement
import Definitions.hex_55.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaConstEqEtaWeberSqOfTripleProductStatement
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeberFunctionProductEqSqrtTwoStatement
import Definitions.hex_ce.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasDerivAtOddJacobiThetaZeroEtaCubeStatement
import Definitions.hex_a1.hex_20.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GaussianOddJacobiThetaEqDerivMulSgStarStatement
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfPeriodDiffThetaFourthOfSigmaStarAdditionStatement
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeberFunctionsRootsOfCubicOfHalfPeriodDiffStatement
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JacobiProductOfThetaWeber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaConstantWeber
open GlobalTheory GlobalTheory.ThetaWeberRoad

theorem GlobalTheory.ThetaWeberRoad.jacobiProduct_of_thetaWeber {τ : UpperHalfPlane} (hTW : ThetaWeber τ)
    (hw : weberF τ * weberF₁ τ * weberF₂ τ = ((Real.sqrt 2 : ℝ) : ℂ)) : JacobiProduct τ := by sorry
