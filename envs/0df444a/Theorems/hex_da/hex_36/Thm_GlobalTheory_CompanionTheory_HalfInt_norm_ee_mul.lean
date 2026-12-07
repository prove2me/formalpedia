-- Prove2me | Theorems.hex_da.hex_36.Thm_GlobalTheory_CompanionTheory_HalfInt_norm_ee_mul
-- name    : GlobalTheory.CompanionTheory.HalfInt.norm_ee_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:35.744197+00:00
-- url     : https://prove2.me/theorems/da36c79c-badf-52ff-973c-d2ad0c50f6c5
-- title:
--   Half Int: norm ee mul
-- statement:
--   The Half Int construction uses the norm ee mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L10-L13

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt

theorem GlobalTheory.CompanionTheory.HalfInt.norm_ee_mul (n : ℤ) (x : ℝ) : ‖ee ((n : ℂ) * (x : ℂ))‖ = 1 := by sorry
