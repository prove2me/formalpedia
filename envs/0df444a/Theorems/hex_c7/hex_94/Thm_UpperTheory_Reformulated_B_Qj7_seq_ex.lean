-- Prove2me | Theorems.hex_c7.hex_94.Thm_UpperTheory_Reformulated_B_Qj7_seq_ex
-- name    : UpperTheory.Reformulated.B.Qj7.seq_ex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:46.628791+00:00
-- url     : https://prove2.me/theorems/c794e6d1-a062-5c66-bee5-6c577381ae34
-- title:
--   Qj7: seq ex
-- statement:
--   The Qj7 construction uses the seq ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SeqEx.lean#L3-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SeqEx.lean#L3-L47

import Mathlib
import Definitions.hex_24.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SeqEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qj7.seq_ex :
    ∀ (S : ℕ → Type),
    (∀ (n : ℕ), Finite (S n)) →
      (∀ (n : ℕ), Nonempty (S n)) →
        ∀ (t : (n : ℕ) → S (n + (1 : ℕ)) → S n), ∃ (u : (n : ℕ) → S n), ∀ (n : ℕ), t n (u (n + (1 : ℕ))) = u n := by sorry
