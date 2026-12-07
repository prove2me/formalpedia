-- Prove2me | Theorems.hex_94.hex_f0.Thm_GlobalTheory_CompanionTheory_HalfIntPR_pref_meas
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.pref_meas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:19.571824+00:00
-- url     : https://prove2.me/theorems/94f09ac1-c4b6-5464-accc-06d16ea4d26e
-- title:
--   Half Int PR: pref meas
-- statement:
--   The Half Int PR construction uses the pref meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L135-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L135-L147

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.pref_meas (L k ν : ℕ) (s : ℂ) : Measurable (pref L k ν s) := by sorry
