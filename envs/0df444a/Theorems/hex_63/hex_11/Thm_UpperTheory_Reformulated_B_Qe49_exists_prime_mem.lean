-- Prove2me | Theorems.hex_63.hex_11.Thm_UpperTheory_Reformulated_B_Qe49_exists_prime_mem
-- name    : UpperTheory.Reformulated.B.Qe49.exists_prime_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:28.00753+00:00
-- url     : https://prove2.me/theorems/631115af-3bfd-4cff-ab5f-8f24d6583119
-- title:
--   Qe49: exists prime mem
-- statement:
--   The Qe49 construction uses the exists prime mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Plc.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Plc.lean#L7-L17

import Mathlib
import Definitions.hex_6c.hex_ad.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Plc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe49.exists_prime_mem :
    ∀ {E : Type} [inst : Field E] [NumberField E] (w : UpperTheory.Reformulated.B.Qe49.Plc E),
      ∃ (q : ℕ), Nat.Prime q ∧ (↑q : NumberField.RingOfIntegers E) ∈ w.asIdeal := by sorry
