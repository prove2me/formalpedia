-- Prove2me | Theorems.hex_83.hex_0b.Thm_UpperTheory_Reformulated_B_Qk10_exists_w
-- name    : UpperTheory.Reformulated.B.Qk10.exists_w
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:47.263698+00:00
-- url     : https://prove2.me/theorems/830befa8-6fe5-4e93-a929-ae15e360c1f1
-- title:
--   Qk10: exists w
-- statement:
--   The Qk10 construction uses the exists w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreLast.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreLast.lean#L3-L23

import Mathlib
import Definitions.hex_4a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk10.exists_w :
    ∀ (K : Type) [inst : Field K] [NumberField K] {p : ℕ},
    Nat.Prime p →
      ∃ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
        (↑p : NumberField.RingOfIntegers K) ∈ w.asIdeal := by sorry
