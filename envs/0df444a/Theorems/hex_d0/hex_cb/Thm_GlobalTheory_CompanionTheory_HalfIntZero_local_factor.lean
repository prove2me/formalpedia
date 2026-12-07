-- Prove2me | Theorems.hex_d0.hex_cb.Thm_GlobalTheory_CompanionTheory_HalfIntZero_local_factor
-- name    : GlobalTheory.CompanionTheory.HalfIntZero.local_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:29.158143+00:00
-- url     : https://prove2.me/theorems/d0cb0a05-3fc6-5373-9d07-aa9487a15237
-- title:
--   Half Int Zero: local factor
-- statement:
--   The Half Int Zero construction uses the local factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L46-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L46-L111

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

theorem GlobalTheory.CompanionTheory.HalfIntZero.local_factor (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) (s : ℂ) (hs : 1 < s.re)
    (p : Nat.Primes) :
    (∑' j : ℕ, (NN 0 ((p : ℕ) ^ j) : ℂ) * (c ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-s)) ^ j) /
        (1 + c ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-s)) =
      (1 - (c ^ 2) ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-(2 * s - 1)))⁻¹ := by sorry
