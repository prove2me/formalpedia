-- Prove2me | Theorems.hex_7d.hex_9d.Thm_GlobalTheory_CompanionTheory_HalfIntPR_im_le_norm
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.im_le_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:55.053795+00:00
-- url     : https://prove2.me/theorems/7d9d43b8-6747-52dc-85ac-d9edf037d11e
-- title:
--   Half Int PR: im le norm
-- statement:
--   The Half Int PR construction uses the im le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L20-L21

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.im_le_norm (z : ℍ) : z.im ≤ ‖(z : ℂ)‖ := by sorry
