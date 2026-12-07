-- Prove2me | Theorems.hex_58.hex_fd.Thm_GlobalTheory_CompanionTheory_HalfIntPR_v_eq
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.v_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:10.891235+00:00
-- url     : https://prove2.me/theorems/58fdb5ef-86f9-594f-ae53-e84c2dae8629
-- title:
--   Half Int PR: v eq
-- statement:
--   The Half Int PR construction uses the v eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L49-L50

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.v_eq (Y T : ℝ) : ((Y : ℂ) + I * (T : ℂ)) = (starRingEnd ℂ) ((Y : ℂ) - I * (T : ℂ)) := by sorry
