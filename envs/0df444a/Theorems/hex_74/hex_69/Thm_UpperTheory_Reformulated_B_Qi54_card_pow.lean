-- Prove2me | Theorems.hex_74.hex_69.Thm_UpperTheory_Reformulated_B_Qi54_card_pow
-- name    : UpperTheory.Reformulated.B.Qi54.card_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:56.412055+00:00
-- url     : https://prove2.me/theorems/7469a4a1-1eb0-4e67-b637-98773b136658
-- title:
--   Qi54: card pow
-- statement:
--   The Qi54 construction uses the card pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CardPow.lean#L3-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CardPow.lean#L3-L21

import Mathlib
import Definitions.hex_43.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi54.card_pow :
    ∀ {E : Type} [inst : Field E] [NumberField E]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) (q : ℕ),
    Nat.Prime q →
      (↑q : NumberField.RingOfIntegers E) ∈ w.asIdeal →
        ∃ (f : ℕ), Nat.card (NumberField.RingOfIntegers E ⧸ w.asIdeal) = q ^ f := by sorry
