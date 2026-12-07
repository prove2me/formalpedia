-- Prove2me | Theorems.hex_91.hex_55.Thm_GlobalTheory_CompanionTheory_HalfIntPR_u_eq
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.u_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:02.956872+00:00
-- url     : https://prove2.me/theorems/91551ae4-7a6c-5862-9938-5056cb34318b
-- title:
--   Half Int PR: u eq
-- statement:
--   The Half Int PR construction uses the u eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L31-L32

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.u_eq (w : ℂ) : ((w.im : ℂ) - I * (w.re : ℂ)) = -I * w := by sorry
