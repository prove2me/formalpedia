-- Prove2me | Theorems.hex_b4.hex_f0.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im_inv_le
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.w_im_inv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:04.741403+00:00
-- url     : https://prove2.me/theorems/b4f04972-fe12-5c83-a6bf-066482ad253b
-- title:
--   Half Int PR: w im inv le
-- statement:
--   The Half Int PR construction uses the w im inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L97-L102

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.w_im_inv_le (z : ℍ) : (-1 / (z : ℂ)).im⁻¹ ≤ Ht z := by sorry
