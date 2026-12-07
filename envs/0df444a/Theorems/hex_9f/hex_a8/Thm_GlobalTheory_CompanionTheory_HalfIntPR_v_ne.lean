-- Prove2me | Theorems.hex_9f.hex_a8.Thm_GlobalTheory_CompanionTheory_HalfIntPR_v_ne
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.v_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:06.803473+00:00
-- url     : https://prove2.me/theorems/9fa8f85e-853f-562f-9d4f-9550c2d3fef9
-- title:
--   Half Int PR: v ne
-- statement:
--   The Half Int PR construction uses the v ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L52-L53

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I

theorem GlobalTheory.CompanionTheory.HalfIntPR.v_ne {Y : ℝ} (hY : 0 < Y) (T : ℝ) : ((Y : ℂ) + I * (T : ℂ)) ≠ 0 := by sorry
