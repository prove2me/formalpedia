-- Prove2me | Theorems.hex_bb.hex_f3.Thm_GlobalTheory_CMUnit_hb_odd
-- name    : GlobalTheory.CMUnit.hb_odd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:56:09.17912+00:00
-- url     : https://prove2.me/theorems/bbf3dfdc-4223-5db7-9971-85cb55b189fa
-- title:
--   CMUnit: hb odd
-- statement:
--   The CMUnit construction uses the hb odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormPrime.lean#L86-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormPrime.lean#L86-L199

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormPrime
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
open GlobalTheory GlobalTheory.CMUnit
open Formalism.MainNotions.GL3Theta

theorem GlobalTheory.CMUnit.hb_odd (dK : ℕ) (L : PeriodPair) (hmod : dK % 4 = 3) (hCM : Formalism.L2.Th1.CM.HasCMBy dK L)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ι : ℂ ≃+* ℂ_[p]) (W : WeierstrassCurve ℂ_[p])
    (hU : Formalism.L2.Th1.E.Unif p L ι W) (hW : Formalism.L2.Th1.E.IntCurve W) (m n : ℤ)
    (hN : ¬ (p : ℤ) ∣ Formalism.L2.Th1.D.normInt dK m n) :
    ‖(ι ((m : ℂ) + (n : ℂ) * Formalism.L2.Th1.CM.omegaK dK) ^ 2 - 1) * (W.b₂ / 12)‖ ≤ 1 := by sorry
