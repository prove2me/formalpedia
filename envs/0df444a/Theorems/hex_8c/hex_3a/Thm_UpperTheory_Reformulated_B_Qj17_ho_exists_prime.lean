-- Prove2me | Theorems.hex_8c.hex_3a.Thm_UpperTheory_Reformulated_B_Qj17_ho_exists_prime
-- name    : UpperTheory.Reformulated.B.Qj17.ho_exists_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:54.186756+00:00
-- url     : https://prove2.me/theorems/8c3a9f85-69b2-4581-97d1-ab8a7054d5da
-- title:
--   Qj17: ho exists prime
-- statement:
--   The Qj17 construction uses the ho exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HoExistsPrime.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HoExistsPrime.lean#L7-L27

import Mathlib
import Definitions.hex_30.hex_7a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HoExistsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qj17.ho_exists_prime :
    ∀ (v : UpperTheory.Reformulated.B.Qj17.Pl) (n : ℕ),
      n ≠ (0 : ℕ) →
        (↑n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal →
          ∃ (p : ℕ), Nat.Prime p ∧ p ∣ n ∧ (↑p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal := by sorry
