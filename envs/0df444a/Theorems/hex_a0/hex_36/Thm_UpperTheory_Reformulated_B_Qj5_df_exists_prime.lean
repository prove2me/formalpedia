-- Prove2me | Theorems.hex_a0.hex_36.Thm_UpperTheory_Reformulated_B_Qj5_df_exists_prime
-- name    : UpperTheory.Reformulated.B.Qj5.df_exists_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:43.356931+00:00
-- url     : https://prove2.me/theorems/a0365d0b-7fc8-5d5d-b65d-bfb39051c0e3
-- title:
--   Qj5: df exists prime
-- statement:
--   The Qj5 construction uses the df exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DfExistsPrime.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DfExistsPrime.lean#L3-L22

import Mathlib
import Definitions.hex_3f.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DfExistsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qj5.df_exists_prime :
    ∀
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℕ),
    n ≠ (0 : ℕ) →
      (↑n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal →
        ∃ (p : ℕ), Nat.Prime p ∧ p ∣ n ∧ (↑p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal := by sorry
