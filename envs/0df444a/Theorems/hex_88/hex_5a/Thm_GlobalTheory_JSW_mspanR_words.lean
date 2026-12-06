-- Prove2me | Theorems.hex_88.hex_5a.Thm_GlobalTheory_JSW_mspanR_words
-- name    : GlobalTheory.JSW.mspanR_words
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:05.992248+00:00
-- url     : https://prove2.me/theorems/885a91e5-d1cc-50af-949e-ed86a6061f6a
-- title:
--   JSW: mspan R words
-- statement:
--   The JSW construction uses the mspan R words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormRapidKernelSmoothSpanSmoothCuspidalBound.lean#L210-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormRapidKernelSmoothSpanSmoothCuspidalBound.lean#L210-L215

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentityStatement
import Definitions.hex_f3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmuStatement
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmoothStatement
import Definitions.hex_8c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperatorStatement
import Definitions.hex_90.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficientStatement
import Definitions.hex_e3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivRealLieChartEqSumKernelOperatorsStatement
import Definitions.hex_d2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOneStatement
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.mspanR_words (hB : GlobalTheory.Published.CuspFormsBoundedGL) {π : CuspSub E a} (hπ : π.IsUnitary) :
    ∀ F ∈ mspanR π, ∃ φ : Sm E a, φ.1 = F ∧
      ∀ l, (GlobalTheory.GLFin.word l φ).1 ∈ mspanR π ∧ IsBCC (GlobalTheory.GLFin.word l φ).1 := by sorry
