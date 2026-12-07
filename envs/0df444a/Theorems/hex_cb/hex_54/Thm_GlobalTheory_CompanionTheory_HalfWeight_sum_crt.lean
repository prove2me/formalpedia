-- Prove2me | Theorems.hex_cb.hex_54.Thm_GlobalTheory_CompanionTheory_HalfWeight_sum_crt
-- name    : GlobalTheory.CompanionTheory.HalfWeight.sum_crt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:56.556659+00:00
-- url     : https://prove2.me/theorems/cb54316a-0d5e-5690-a507-89e813ed2100
-- title:
--   Half Weight: sum crt
-- statement:
--   The Half Weight construction uses the sum crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L91-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L91-L125

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset

theorem GlobalTheory.CompanionTheory.HalfWeight.sum_crt (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (h : Nat.Coprime M d) (G : ℤ → ℂ)
    (hG : ∀ x, G (x + ((M * d : ℕ) : ℤ)) = G x) :
    ∑ x ∈ range (M * d), G (x : ℤ) =
      ∑ x1 ∈ range M, ∑ x2 ∈ range d, G ((d : ℤ) * x1 + M * x2) := by sorry
