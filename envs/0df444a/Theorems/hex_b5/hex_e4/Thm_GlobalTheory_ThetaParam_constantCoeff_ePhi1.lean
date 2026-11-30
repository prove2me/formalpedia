-- Prove2me | Theorems.hex_b5.hex_e4.Thm_GlobalTheory_ThetaParam_constantCoeff_ePhi1
-- name    : GlobalTheory.ThetaParam.constantCoeff_ePhi1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:31:56.135219+00:00
-- url     : https://prove2.me/theorems/b5e43595-6881-56e1-89e8-d6779a6d04e0
-- title:
--   Theta Param: constant Coeff e Phi1
-- statement:
--   The Theta Param construction uses the constant Coeff e Phi1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L237-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L237-L253

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaParam
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaParam.constantCoeff_ePhi1 (g : GL3Theta.G1 p) (hw : IsWq g.W g.wq) (h1 : deriv (sgStar g.abelian₂) 0 = 1) :
    constantCoeff (ePhi1 g.lam g.abelian₂ g.C g.wq) = 1 := by sorry
