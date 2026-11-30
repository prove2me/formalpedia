-- Prove2me | Theorems.hex_d5.hex_47.Thm_GlobalTheory_ThetaAlgebraic_good_theta
-- name    : GlobalTheory.ThetaAlgebraic.good_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:55:04.172419+00:00
-- url     : https://prove2.me/theorems/d547fdc1-a428-55ce-b657-39d1cbc2eb22
-- title:
--   Theta Algebraic: good theta
-- statement:
--   The Theta Algebraic construction uses the good theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio.lean#L558-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio.lean#L558-L573

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrtStatement
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDualStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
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
noncomputable section
open GlobalTheory GlobalTheory.ThetaAlgebraic
variable {D : D7} {N N' : ℕ}
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
variable {r : ℕ} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
variable {cc δ}

theorem GlobalTheory.ThetaAlgebraic.good_theta (hG : admG1 D) (hU : use1 D) (hC : Crv D cc δ) (hb : OnB D b) {t0 : ℂ}
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) :
    Good cc δ b (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0)) := by sorry
