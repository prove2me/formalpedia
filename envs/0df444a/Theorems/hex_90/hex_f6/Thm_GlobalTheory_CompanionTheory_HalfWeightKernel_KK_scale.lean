-- Prove2me | Theorems.hex_90.hex_f6.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_KK_scale
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.KK_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:58.592157+00:00
-- url     : https://prove2.me/theorems/90f614d1-4993-5865-a3be-040ad46e00a4
-- title:
--   Half Weight Kernel: KK scale
-- statement:
--   The Half Weight Kernel construction uses the KK scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L55-L65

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

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.KK_scale (α β : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    KK α β y x = (y : ℂ) ^ (-α - β) * KK α β 1 (x / y) := by sorry
