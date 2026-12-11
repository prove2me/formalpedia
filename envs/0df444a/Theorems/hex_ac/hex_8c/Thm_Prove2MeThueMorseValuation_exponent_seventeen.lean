-- Prove2me | Theorems.hex_ac.hex_8c.Thm_Prove2MeThueMorseValuation_exponent_seventeen
-- name    : Prove2MeThueMorseValuation.exponent_seventeen
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:40:24.340082+00:00
-- url     : https://prove2.me/theorems/ac8c35ae-6eb9-5baf-ae2e-691824d2f59f
-- title:
--   The exact smaller counterexample
-- statement:
--   The coefficients of T¹⁷ at positions 503 and 504 have valuations 18 and 19 respectively. [Original source](https://arxiv.org/pdf/1703.01955) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-valuation/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-valuation/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gawron-miska-ulas-thue-morse-valuation/README.md)
-- source:
--   Gawron, Miska and Ulas, Arithmetic properties of coefficients of powers of the Thue–Morse generating series, Conjecture 5.2, https://arxiv.org/pdf/1703.01955

import Definitions.hex_9f.hex_50.Def_Prove2MeThueMorseValuation

open Prove2MeThueMorseValuation

open scoped BigOperators

theorem Prove2MeThueMorseValuation.exponent_seventeen :
    valuation (coefficient 17 503)=18 ∧ valuation (coefficient 17 504)=19 := by sorry
