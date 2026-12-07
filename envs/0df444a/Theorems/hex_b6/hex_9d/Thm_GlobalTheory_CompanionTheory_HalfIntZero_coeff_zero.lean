-- Prove2me | Theorems.hex_b6.hex_9d.Thm_GlobalTheory_CompanionTheory_HalfIntZero_coeff_zero
-- name    : GlobalTheory.CompanionTheory.HalfIntZero.coeff_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:27.984716+00:00
-- url     : https://prove2.me/theorems/b69d138a-0954-5229-9ec4-d078ec08caf4
-- title:
--   Half Int Zero: coeff zero
-- statement:
--   The Half Int Zero construction uses the coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L113-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L113-L127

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

theorem GlobalTheory.CompanionTheory.HalfIntZero.coeff_zero (hN : N2) (hA : A2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) (s : ℂ) (hs : 2 < s.re) :
    DirichletCharacter.LFunction (c ^ 2) (2 * s) * Dn c 0 s =
      LSeries (fun n : ℕ => (c ^ 2) (n : ZMod M)) (2 * s - 1) := by sorry
