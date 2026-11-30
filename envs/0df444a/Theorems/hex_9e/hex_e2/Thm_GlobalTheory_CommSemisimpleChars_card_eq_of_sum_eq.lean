-- Prove2me | Theorems.hex_9e.hex_e2.Thm_GlobalTheory_CommSemisimpleChars_card_eq_of_sum_eq
-- name    : GlobalTheory.CommSemisimpleChars.card_eq_of_sum_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:40:10.069555+00:00
-- url     : https://prove2.me/theorems/9ee24873-cd44-48eb-9d81-3419ea291392
-- title:
--   Comm Semisimple Chars: card eq of sum eq
-- statement:
--   The Comm Semisimple Chars construction uses the card eq of sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointEigenDecomposition.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointEigenDecomposition.lean#L8-L30

import Mathlib
import Definitions.hex_2f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CommSemisimpleChars
open Classical

theorem GlobalTheory.CommSemisimpleChars.card_eq_of_sum_eq {H ι κ : Type} [Monoid H] [Fintype ι] [Fintype κ]
    (a : ι → (H →* ℂ)) (c : κ → (H →* ℂ)) (h : ∀ g, ∑ j, a j g = ∑ i, c i g) (ψ : H →* ℂ) :
    (Finset.univ.filter fun j => a j = ψ).card = (Finset.univ.filter fun i => c i = ψ).card := by sorry
