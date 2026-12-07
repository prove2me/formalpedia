-- Prove2me | Theorems.hex_c3.hex_26.Thm_GlobalTheory_CompanionTheory_HalfIntPR_norm_pref
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.norm_pref
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:38.792659+00:00
-- url     : https://prove2.me/theorems/c32683ca-2932-573a-8913-bc0fa3b05ace
-- title:
--   Half Int PR: norm pref
-- statement:
--   The Half Int PR construction uses the norm pref property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L110-L119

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.norm_pref (L k ν : ℕ) (hL : 0 < L) (s : ℂ) (z : ℍ) :
    ‖pref L k ν s z‖ = z.im ^ (om k ν s).re * (L : ℝ) ^ (-(s.re + 1 / 2)) * ‖(z : ℂ)‖⁻¹ ^ (s.re + 1 / 2) := by sorry
