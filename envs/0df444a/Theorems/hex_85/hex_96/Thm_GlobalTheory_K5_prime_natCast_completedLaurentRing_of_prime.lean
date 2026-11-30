-- Prove2me | Theorems.hex_85.hex_96.Thm_GlobalTheory_K5_prime_natCast_completedLaurentRing_of_prime
-- name    : GlobalTheory.K5.prime_natCast_completedLaurentRing_of_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:18.459257+00:00
-- url     : https://prove2.me/theorems/8596b41d-5c3e-4201-b8e9-d5e1f6712d5a
-- title:
--   K5: prime nat Cast completed Laurent Ring of prime
-- statement:
--   The K5 construction uses the prime nat Cast completed Laurent Ring of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrime.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrime.lean#L25-L25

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

theorem GlobalTheory.K5.prime_natCast_completedLaurentRing_of_prime : ∀ (p : ℕ) [Fact p.Prime], Prime (p : O0 p) := by sorry
