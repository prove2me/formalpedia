-- Prove2me | Theorems.hex_d7.hex_e9.Thm_GlobalTheory_CompanionTheory_HalfIntPR_re_u
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.re_u
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:43.190337+00:00
-- url     : https://prove2.me/theorems/d7e90d97-3420-54f5-b832-e8b1371ad39b
-- title:
--   Half Int PR: re u
-- statement:
--   The Half Int PR construction uses the re u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L40-L40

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.re_u (Y T : ℝ) : ((Y : ℂ) - I * (T : ℂ)).re = Y := by sorry
