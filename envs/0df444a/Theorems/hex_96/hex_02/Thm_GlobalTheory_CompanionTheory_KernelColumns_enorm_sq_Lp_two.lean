-- Prove2me | Theorems.hex_96.hex_02.Thm_GlobalTheory_CompanionTheory_KernelColumns_enorm_sq_Lp_two
-- name    : GlobalTheory.CompanionTheory.KernelColumns.enorm_sq_Lp_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T11:51:04.797195+00:00
-- url     : https://prove2.me/theorems/9602708b-ab0b-4ee0-899b-1da88dcdec85
-- title:
--   Kernel Columns: enorm sq Lp two
-- statement:
--   The Kernel Columns construction uses the enorm sq Lp two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VecCloseOfKerBasicColSq.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VecCloseOfKerBasicColSq.lean#L18-L22

import Definitions.hex_47.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_VecClose
import Definitions.hex_c2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VecCloseOfKerBasicColSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.BcB.E1
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KernelColumns

theorem GlobalTheory.CompanionTheory.KernelColumns.enorm_sq_Lp_two {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Lp ℂ 2 ν) :
    ‖f‖ₑ ^ 2 = ∫⁻ z, ‖(f : α → ℂ) z‖ₑ ^ 2 ∂ν := by sorry
