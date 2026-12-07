-- Prove2me | Theorems.hex_66.hex_9a.Thm_GlobalTheory_CompanionTheory_HalfWeight_mul_exp_le_of_abs_le
-- name    : GlobalTheory.CompanionTheory.HalfWeight.mul_exp_le_of_abs_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:49.287403+00:00
-- url     : https://prove2.me/theorems/669adea4-0bbf-5eee-919f-37f618f0a683
-- title:
--   Half Weight: mul exp le of abs le
-- statement:
--   The Half Weight construction uses the mul exp le of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierContinuationDecay.lean#L40-L48

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_96.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierContinuationDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.mul_exp_le_of_abs_le {c E y : ℝ} (hy : 0 ≤ y) (hc : |c| ≤ E) :
    c * Real.exp (c * y) ≤ E * Real.exp (E * y) := by sorry
