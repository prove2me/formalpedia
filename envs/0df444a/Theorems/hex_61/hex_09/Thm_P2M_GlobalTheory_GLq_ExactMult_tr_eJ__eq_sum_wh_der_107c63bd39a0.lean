-- Prove2me | Theorems.hex_61.hex_09.Thm_P2M_GlobalTheory_GLq_ExactMult_tr_eJ__eq_sum_wh_der_107c63bd39a0
-- name    : P2M_GlobalTheory_GLq_ExactMult_tr_eJ__eq_sum_wh_der_107c63bd39a0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:18:34.552072+00:00
-- url     : https://prove2.me/theorems/6109cbd5-d802-5ca1-9fff-42013232d0bf
-- title:
--   P2 M Global Theory GLq Exact Mult tr e J  eq sum wh der 107c63bd39a0: P2 M Global Theory GLq Exact Mult tr e J  eq sum wh der 107c63bd39a0
-- statement:
--   The P2 M Global Theory GLq Exact Mult tr e J  eq sum wh der 107c63bd39a0 construction uses the P2 M Global Theory GLq Exact Mult tr e J  eq sum wh der 107c63bd39a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceUnitriangularColumnVanishingIdempotentEqSum.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceUnitriangularColumnVanishingIdempotentEqSum.lean#L69-L92

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFun
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
import Definitions.hex_8b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocityStatement
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ExactMult
open GlobalTheory.GLm

theorem P2M_GlobalTheory_GLq_ExactMult_tr_eJ__eq_sum_wh_der_107c63bd39a0 : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (N k : ℕ), 1 ≤ k →
    k < N → ∀ χ : Gn g N → ℂ, IsClass χ → tr (eJ' g N k ψ) χ =
      (∑ i ∈ Finset.range k, wh ψ (der ψ i χ) * ((g : ℂ) ^ (k - i) - (g : ℂ) ^ (k - i - 1))) +
        wh ψ (der ψ k χ) := by sorry

alias «GlobalTheory».«GLq».«ExactMult».«tr_eJ'_eq_sum_wh_der» := P2M_GlobalTheory_GLq_ExactMult_tr_eJ__eq_sum_wh_der_107c63bd39a0
