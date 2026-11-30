-- Prove2me | Theorems.hex_d8.hex_a8.Thm_GlobalTheory_exists_mem_fractionalIdeal_generator_at_primes_over
-- name    : GlobalTheory.exists_mem_fractionalIdeal_generator_at_primes_over
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:35.35692+00:00
-- url     : https://prove2.me/theorems/d8a849c5-4875-4ff1-9fe2-111aad02b510
-- title:
--   Global Theory: exists mem fractional Ideal generator at primes over
-- statement:
--   The Global Theory construction uses the exists mem fractional Ideal generator at primes over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealGeneratorAtPrimesOver.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealGeneratorAtPrimesOver.lean#L63-L80

import Mathlib
import Definitions.hex_27.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealGeneratorAtPrimesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.exists_mem_fractionalIdeal_generator_at_primes_over :
    ∀ (E : Type) [Field E] [NumberField E] (c : FractionalIdeal (nonZeroDivisors (𝓞 E)) E),
      c ≠ 0 → ∀ N : 𝓞 E, N ≠ 0 → ∃ a : E, a ∈ c ∧ ∀ Q : Ideal (𝓞 E), Q.IsMaximal → N ∈ Q →
        a ∉ (Q : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c := by sorry
