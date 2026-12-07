-- Prove2me | Theorems.hex_53.hex_02.Thm_GlobalTheory_CompanionTheory_HalfIntPR_one_le_Ht
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.one_le_Ht
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:52.787695+00:00
-- url     : https://prove2.me/theorems/5302c8a2-dace-5067-864f-0bfbd74e09d9
-- title:
--   Half Int PR: one le Ht
-- statement:
--   The Half Int PR construction uses the one le Ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L73-L88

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

theorem GlobalTheory.CompanionTheory.HalfIntPR.one_le_Ht (z : ℍ) : z.im ≤ Ht z ∧ z.im⁻¹ ≤ Ht z ∧ 1 ≤ Ht z := by sorry
