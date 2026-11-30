-- Prove2me | Theorems.hex_cb.hex_5b.Thm_GlobalTheory_LocalDivisor_prime_eq_of_mem
-- name    : GlobalTheory.LocalDivisor.prime_eq_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:05.697079+00:00
-- url     : https://prove2.me/theorems/cb5b0bb6-9202-5571-9826-34cfb1dfd992
-- title:
--   Local Divisor: prime eq of mem
-- statement:
--   The Local Divisor construction uses the prime eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L84-L87

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LocalDivisor.prime_eq_of_mem (P : HeightOneSpectrum (𝓞 E)) {ℓ ℓ' : ℕ} (h : ℓ.Prime) (h' : ℓ'.Prime)
    (hm : (ℓ : 𝓞 E) ∈ P.asIdeal) (hm' : (ℓ' : 𝓞 E) ∈ P.asIdeal) : ℓ = ℓ' := by sorry
