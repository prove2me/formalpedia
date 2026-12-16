-- Prove2me | Theorems.hex_b2.hex_b4.Thm_Prove2MeNormalGraphCoverOrder_sharp_polynomial_degree
-- name    : Prove2MeNormalGraphCoverOrder.sharp_polynomial_degree
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:57.318886+00:00
-- url     : https://prove2.me/theorems/b2b435ee-82ce-5f9c-a41b-1b9aeebdaf31
-- title:
--   Order upper bound and matching growth degree
-- statement:
--   For all positive c,s, any graph admitting a normal cover with clique size at most c and independent-set size at most s has at most ∑ᶜᵢ₌₁sⁱ vertices. If s≥c+1 and b=⌊(s−1)/c⌋+1, a graph with such a cover has at least ∑ᶜᵢ₌₁bⁱ vertices. [Original source](https://arxiv.org/pdf/1601.01129#page=15) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gajser-mohar-polynomial-normal-cover/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gajser-mohar-polynomial-normal-cover/REVIEW.md)
-- source:
--   Gajser and Mohar, Minimal Normal Graph Covers, concluding question in §4, https://arxiv.org/pdf/1601.01129#page=15

import Definitions.hex_cb.hex_5d.Def_Prove2MeNormalGraphCoverOrder

open Prove2MeNormalGraphCoverOrder

open scoped BigOperators

theorem Prove2MeNormalGraphCoverOrder.sharp_polynomial_degree (c s : ℕ) (hc : 0 < c) (hs : 0 < s) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasNormalCover c s G →
      n ≤ growth c s) ∧
    (c + 1 ≤ s → ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasNormalCover c s G ∧
      growth c ((s - 1) / c + 1) ≤ n) := by sorry
