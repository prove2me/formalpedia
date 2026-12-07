-- Prove2me | Theorems.hex_4b.hex_94.Thm_GlobalTheory_CompanionTheory_HalfIntPR_pref_diff
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.pref_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:09.647992+00:00
-- url     : https://prove2.me/theorems/4b942211-2903-53a3-b428-be4a267a3217
-- title:
--   Half Int PR: pref diff
-- statement:
--   The Half Int PR construction uses the pref diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L121-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L121-L133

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.pref_diff (L k ν : ℕ) (hL : 0 < L) (z : ℍ) : Differentiable ℂ fun s => pref L k ν s z := by sorry
