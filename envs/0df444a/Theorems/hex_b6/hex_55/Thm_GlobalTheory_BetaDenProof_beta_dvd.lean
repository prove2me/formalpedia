-- Prove2me | Theorems.hex_b6.hex_55.Thm_GlobalTheory_BetaDenProof_beta_dvd
-- name    : GlobalTheory.BetaDenProof.beta_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:42:20.350095+00:00
-- url     : https://prove2.me/theorems/b65516e4-c3b7-5eb1-897a-30057a605c48
-- title:
--   Beta Den Proof: beta dvd
-- statement:
--   The Beta Den Proof construction uses the beta dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaIntegralDenominatorBound.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaIntegralDenominatorBound.lean#L19-L41

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_07.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaIntegralDenominatorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.BetaDenProof

theorem GlobalTheory.BetaDenProof.beta_dvd {Λ w : ℕ} (h : ∀ t, 1 ≤ t → t ≤ w → t ∣ Λ) :
    ∀ k j : ℕ, j + k + 1 ≤ w → (j + k + 1).factorial ∣ Λ * (j.factorial * k.factorial) := by sorry
