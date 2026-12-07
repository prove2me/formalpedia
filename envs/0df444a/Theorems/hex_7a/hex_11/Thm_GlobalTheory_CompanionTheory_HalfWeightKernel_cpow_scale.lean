-- Prove2me | Theorems.hex_7a.hex_11.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_cpow_scale
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.cpow_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:56.080416+00:00
-- url     : https://prove2.me/theorems/7a11fd26-426e-52c0-80f9-96d1ae9d8e62
-- title:
--   Half Weight Kernel: cpow scale
-- statement:
--   The Half Weight Kernel construction uses the cpow scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L47-L53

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

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.cpow_scale {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : w ≠ 0) (r : ℂ) :
    ((y : ℂ) * w) ^ r = (y : ℂ) ^ r * w ^ r := by sorry
