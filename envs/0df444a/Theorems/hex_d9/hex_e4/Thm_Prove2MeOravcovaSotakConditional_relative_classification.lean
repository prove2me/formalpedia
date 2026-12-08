-- Prove2me | Theorems.hex_d9.hex_e4.Thm_Prove2MeOravcovaSotakConditional_relative_classification
-- name    : Prove2MeOravcovaSotakConditional.relative_classification
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:19.172482+00:00
-- url     : https://prove2.me/theorems/d9e4cc54-2388-50a2-a04b-a50f4514dbc1
-- title:
--   The exact conditional classification at all four sizes
-- statement:
--   Assuming R5 through R8, a primitive positive distance set D with k in {5,6,7,8} has chromatic number k+1 exactly for the given infinite family and the three specified exceptions. [Original source](https://arxiv.org/abs/2401.12347) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/oravcova-sotak/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/OravcovaSotakClassification.lean)
-- source:
--   Oravcová and Soták, On a problem concerning integer distance graphs, Conjecture 2.7, https://arxiv.org/abs/2401.12347

import Definitions.hex_10.hex_52.Def_Prove2MeOravcovaSotakConditional

open Prove2MeOravcovaSotakConditional

open scoped BigOperators

theorem Prove2MeOravcovaSotakConditional.relative_classification (_h5 : R5) (_h6 : R6) (_h7 : R7) (_h8 : R8)
    (k : ℕ) (_hk : k ∈ [5,6,7,8]) (D : List ℕ) (_hD : Primitive k D) :
    (graph D).chromaticNumber = (k : ℕ∞)+1 ↔ Classified k D := by sorry
