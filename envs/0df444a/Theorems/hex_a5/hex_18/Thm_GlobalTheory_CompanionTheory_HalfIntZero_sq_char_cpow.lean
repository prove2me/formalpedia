-- Prove2me | Theorems.hex_a5.hex_18.Thm_GlobalTheory_CompanionTheory_HalfIntZero_sq_char_cpow
-- name    : GlobalTheory.CompanionTheory.HalfIntZero.sq_char_cpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:49.987262+00:00
-- url     : https://prove2.me/theorems/a518ec82-25ef-52e7-8a14-dc1ba729a608
-- title:
--   Half Int Zero: sq char cpow
-- statement:
--   The Half Int Zero construction uses the sq char cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L36-L44

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumFloorHalf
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntZero
variable {M : ℕ} [NeZero M]
omit [NeZero M]

theorem GlobalTheory.CompanionTheory.HalfIntZero.sq_char_cpow (c : DirichletCharacter ℂ M) (p : ℕ) (hp : p ≠ 0) (s : ℂ) :
    (c ^ 2) (p : ZMod M) * (p : ℂ) ^ (-(2 * s - 1)) = p * (c (p : ZMod M) * (p : ℂ) ^ (-s)) ^ 2 := by sorry
