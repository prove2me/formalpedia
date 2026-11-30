-- Prove2me | Theorems.hex_d7.hex_d2.Thm_UpperTheory_Reformulated_B_Qk1_triple_ne
-- name    : UpperTheory.Reformulated.B.Qk1.triple_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:46.923058+00:00
-- url     : https://prove2.me/theorems/d7d2339f-4f30-55b7-b82f-fe0d5f183738
-- title:
--   Qk1: triple ne
-- statement:
--   The Qk1 construction uses the triple ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TripleNe.lean#L3-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TripleNe.lean#L3-L13

import Mathlib
import Definitions.hex_be.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TripleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk1.triple_ne :
    ∀ {R ι : Type} [inst : CommRing R] [inst_1 : Fintype ι]
    {A Y B : Matrix ι ι R} {a b : ι},
    (A * Y * B) a b ≠ (0 : R) → ∃ (c : ι) (d : ι), A a c ≠ (0 : R) ∧ Y c d ≠ (0 : R) ∧ B d b ≠ (0 : R) := by sorry
