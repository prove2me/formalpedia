-- Prove2me | Theorems.hex_59.hex_a1.Thm_UpperTheory_valuationSubring_unique_of_prime
-- name    : UpperTheory.valuationSubring_unique_of_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:57.315777+00:00
-- url     : https://prove2.me/theorems/59a1e6d3-2837-4687-b3ae-2cec2061e82f
-- title:
--   Upper Theory: valuation Subring unique of prime
-- statement:
--   The Upper Theory construction uses the valuation Subring unique of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationSubringUniqueOfPrime.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationSubringUniqueOfPrime.lean#L34-L37

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_3c.hex_f5.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationSubringUniqueOfPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical

theorem UpperTheory.valuationSubring_unique_of_prime :
    ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : ValuationSubring F), (∀ x : 𝓞 F, (x : F) ∈ W.nonunits ↔ x ∈ v.asIdeal) → (∀ x : 𝓞 F, (x : F) ∈ W'.nonunits ↔ x ∈ v.asIdeal) → W = W' := by sorry
