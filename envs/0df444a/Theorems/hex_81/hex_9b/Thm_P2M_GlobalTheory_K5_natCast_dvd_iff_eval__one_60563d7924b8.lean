-- Prove2me | Theorems.hex_81.hex_9b.Thm_P2M_GlobalTheory_K5_natCast_dvd_iff_eval__one_60563d7924b8
-- name    : P2M_GlobalTheory_K5_natCast_dvd_iff_eval__one_60563d7924b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:06.301929+00:00
-- url     : https://prove2.me/theorems/819bf317-7dff-433b-9134-7897e6b2f228
-- title:
--   P2 M Global Theory K5 nat Cast dvd iff eval  one 60563d7924b8: P2 M Global Theory K5 nat Cast dvd iff eval  one 60563d7924b8
-- statement:
--   The P2 M Global Theory K5 nat Cast dvd iff eval  one 60563d7924b8 construction uses the P2 M Global Theory K5 nat Cast dvd iff eval  one 60563d7924b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrime.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrime.lean#L11-L13

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionValuationRingCompleteValuationDoma
import Definitions.hex_81.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]

theorem P2M_GlobalTheory_K5_natCast_dvd_iff_eval__one_60563d7924b8 (x : O0 p) :
    (p : O0 p) ∣ x ↔ AdicCompletion.evalₐ (pI p) 1 x = 0 := by sorry

alias «GlobalTheory».«K5».«natCast_dvd_iff_evalₐ_one» := P2M_GlobalTheory_K5_natCast_dvd_iff_eval__one_60563d7924b8
