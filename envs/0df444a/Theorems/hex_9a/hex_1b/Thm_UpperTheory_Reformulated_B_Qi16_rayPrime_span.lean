-- Prove2me | Theorems.hex_9a.hex_1b.Thm_UpperTheory_Reformulated_B_Qi16_rayPrime_span
-- name    : UpperTheory.Reformulated.B.Qi16.rayPrime_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:42.927074+00:00
-- url     : https://prove2.me/theorems/9a1b5541-523b-522c-9551-642e49ee6d54
-- title:
--   Qi16: ray Prime span
-- statement:
--   The Qi16 construction uses the ray Prime span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RayPrimeSpan.lean#L3-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RayPrimeSpan.lean#L3-L20

import Mathlib
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RayPrimeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi16.rayPrime_span :
    ∀
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (p : ℕ),
    Nat.Prime p →
      (↑p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal → v.asIdeal = Ideal.span {(↑p : NumberField.RingOfIntegers ℚ)} := by sorry
