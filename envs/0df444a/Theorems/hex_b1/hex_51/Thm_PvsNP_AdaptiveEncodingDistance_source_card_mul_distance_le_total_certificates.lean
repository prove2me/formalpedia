-- Prove2me | Theorems.hex_b1.hex_51.Thm_PvsNP_AdaptiveEncodingDistance_source_card_mul_distance_le_total_certificates
-- name    : PvsNP.AdaptiveEncodingDistance.source_card_mul_distance_le_total_certificates
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T18:56:48.337273+00:00
-- url     : https://prove2.me/theorems/b151cf89-5c0c-532d-943d-be7a49a21545
-- title:
--   Input distance forces a total output-certificate budget
-- statement:
--   Fix an input word to a Boolean encoding and an input-coordinate certificate for every output bit at that word. If flipping any one input coordinate changes at least distance output positions, then the sum of the certificate sizes is at least the number of input coordinates times distance.
-- source:
--   Distance overhead of local encoders into degree-bounded evaluation codes.

import Mathlib

theorem PvsNP.AdaptiveEncodingDistance.source_card_mul_distance_le_total_certificates
    {Input Output : Type*} [Fintype Input] [Fintype Output] [DecidableEq Input]
    (encode : (Input → Bool) → Output → Bool) (base : Input → Bool)
    (reads : Output → Finset Input) (distance : ℕ)
    (determines : ∀ j other, (∀ i ∈ reads j, base i = other i) → encode base j = encode other j)
    (separated : ∀ i : Input,
      distance ≤ (Finset.univ.filter fun j =>
        encode base j ≠ encode (Function.update base i (!base i)) j).card) :
    Fintype.card Input * distance ≤ ∑ j : Output, (reads j).card := by sorry
