-- Prove2me | Theorems.hex_66.hex_da.Thm_GlobalTheory_NormSum_Term_differentiable_evenTheta
-- name    : GlobalTheory.NormSum.Term.differentiable_evenTheta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:53:51.291532+00:00
-- url     : https://prove2.me/theorems/66da62da-dfa3-52f5-80a6-b78bba51173a
-- title:
--   Term: differentiable even Theta
-- statement:
--   The Term construction uses the differentiable even Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicValuationThetaKernelJetBound.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicValuationThetaKernelJetBound.lean#L148-L157

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_ea.hex_00.Thm_Formalism_L2_Th1_Top_ThetaHomothety_differentiable_evenTheta
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_Mem_Col2_ThetaVec_differentiable_evenTheta
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0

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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term

theorem GlobalTheory.NormSum.Term.differentiable_evenTheta (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ t0 : ℂ) (h : Crv D cc δ) :
    Differentiable ℂ (GL3Theta.th0 (lamOf D cc δ) t0) := by sorry
