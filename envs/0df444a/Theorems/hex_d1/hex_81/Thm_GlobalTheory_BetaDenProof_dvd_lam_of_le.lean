-- Prove2me | Theorems.hex_d1.hex_81.Thm_GlobalTheory_BetaDenProof_dvd_lam_of_le
-- name    : GlobalTheory.BetaDenProof.dvd_lam_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:42:20.981024+00:00
-- url     : https://prove2.me/theorems/d181d77b-a90c-5e88-b111-e2c7329c9688
-- title:
--   Beta Den Proof: dvd lam of le
-- statement:
--   The Beta Den Proof construction uses the dvd lam of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaIntegralDenominatorBound.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaIntegralDenominatorBound.lean#L8-L17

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

theorem GlobalTheory.BetaDenProof.dvd_lam_of_le {l w t : ℕ} (hl : l.Prime) (ht : 1 ≤ t) (htw : t ≤ w) :
    t ∣ (∏ s ∈ Finset.Icc 1 w, ordCompl[l] s) * l ^ Nat.log l w := by sorry
