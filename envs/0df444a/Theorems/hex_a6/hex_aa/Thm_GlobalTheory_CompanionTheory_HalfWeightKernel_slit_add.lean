-- Prove2me | Theorems.hex_a6.hex_aa.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_slit_add
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.slit_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:26.875818+00:00
-- url     : https://prove2.me/theorems/a6aa2e60-102b-5f0c-8132-a8036b6f6af1
-- title:
--   Half Weight Kernel: slit add
-- statement:
--   The Half Weight Kernel construction uses the slit add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L12-L13

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.slit_add {y : ℝ} (hy : 0 < y) (x : ℝ) : (y : ℂ) + I * x ∈ slitPlane := by sorry
