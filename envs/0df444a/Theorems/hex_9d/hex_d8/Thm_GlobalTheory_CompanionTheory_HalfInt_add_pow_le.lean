-- Prove2me | Theorems.hex_9d.hex_d8.Thm_GlobalTheory_CompanionTheory_HalfInt_add_pow_le
-- name    : GlobalTheory.CompanionTheory.HalfInt.add_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:28.353178+00:00
-- url     : https://prove2.me/theorems/9dd8abcb-0900-5085-8f54-6f332155b71f
-- title:
--   Half Int: add pow le
-- statement:
--   The Half Int construction uses the add pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L29-L37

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

theorem GlobalTheory.CompanionTheory.HalfInt.add_pow_le {A A' : ℕ} (h : A ≤ A') {y : ℝ} (hy : 0 < y) :
    y ^ A + y⁻¹ ^ A ≤ 2 * (y ^ A' + y⁻¹ ^ A') := by sorry
