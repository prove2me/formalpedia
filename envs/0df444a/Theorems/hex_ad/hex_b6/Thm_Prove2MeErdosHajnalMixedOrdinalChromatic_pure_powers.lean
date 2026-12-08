-- Prove2me | Theorems.hex_ad.hex_b6.Thm_Prove2MeErdosHajnalMixedOrdinalChromatic_pure_powers
-- name    : Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:47.941487+00:00
-- url     : https://prove2.me/theorems/adb6375a-1e33-5cc2-8460-c3eccf8c607d
-- title:
--   At regular κ only positive finite powers occur
-- statement:
--   For any regular uncountable cardinal κ and infinite μ<κ, an ordinal τ of size κ has a witness of global chromatic number κ exactly if there is a cardinal-local witness on κ and τ is a positive finite ordinal power of κ. [Original source](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-SPECTRUM.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-REVIEW.md)
-- source:
--   Erdős–Hajnal, Erdős Problem 919, later conditional mixed-order classification, https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3

import Definitions.hex_79.hex_9e.Def_Prove2MeErdosHajnalMixedOrdinalChromatic

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers (μ κ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hReg : κ.IsRegular) (τ : Ordinal) (hτ : τ.card=κ) :
    OrdinalWitness τ μ κ ↔ CardinalWitness κ μ κ ∧
      ∃ d : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d := by sorry
