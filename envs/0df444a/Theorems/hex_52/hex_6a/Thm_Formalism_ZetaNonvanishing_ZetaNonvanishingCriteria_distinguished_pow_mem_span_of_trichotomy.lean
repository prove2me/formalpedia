-- Prove2me | Theorems.hex_52.hex_6a.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_distinguished_pow_mem_span_of_trichotomy
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.distinguished_pow_mem_span_of_trichotomy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:41:32.062927+00:00
-- url     : https://prove2.me/theorems/526adabe-cee3-5a63-8803-8f0c13856fd8
-- title:
--   Zeta Nonvanishing Criteria: distinguished pow mem span of trichotomy
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the distinguished pow mem span of trichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L179-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L179-L206

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.distinguished_pow_mem_span_of_trichotomy {R : Type} [CommRing R] (Q l ε u' w : R) (ℓ b r σ L : ℕ)
    (hterm : ∀ k ≤ (ℓ - 1) * r, L ≤ σ + k ∨
      (1 ≤ r ∧ b ≤ (ℓ - 1) * r + ℓ * ((ℓ - 1) * r - k)) ∨
        L + b + 1 ≤ σ + k + r + ((ℓ - 1) * r + ℓ * ((ℓ - 1) * r - k)) + 1) :
    l ^ σ * (w * (Q - l) * Q ^ (ℓ - 1) * (l * ε + u' * Q ^ ℓ) ^ (ℓ - 1)) ^ r ∈
      Ideal.span {l ^ L, (Q - l) * Q ^ b} := by sorry
