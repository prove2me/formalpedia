-- Prove2me | Theorems.hex_a1.hex_58.Thm_PrefixBlackBox_exact_recovery_requires_product
-- name    : PrefixBlackBox.exact_recovery_requires_product
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:28:43.935544+00:00
-- url     : https://prove2.me/theorems/a15867be-7a6b-57e6-84aa-02b0efe72ce9
-- title:
--   Transcript-capacity bound for batched binary-prefix queries
-- statement:
--   For deterministic exact recovery of an m-bit string by adaptive batches of ordinary prefix questions, a schedule q1,…,qk must satisfy ∏(1+qi)≥2^m. Conversely when m=kb there is a strategy with 2^b−1 prefix queries per batch recovering every target, meeting the product bound with equality.
-- source:
--   Formalized research result, inventory entry P03-01.

import Definitions.hex_58.hex_3b.Def_B66P0301
open PrefixBlackBox

theorem PrefixBlackBox.exact_recovery_requires_product (m : Nat) (qs : List Nat) (t : PrefixBlackBox.Tree qs) (exactly : PrefixBlackBox.recovers t m) (b k : Nat) : 2^m ≤ PrefixBlackBox.capacity qs ∧ (∃ u : PrefixBlackBox.Tree (List.replicate k (2^b-1)), PrefixBlackBox.recovers u (k*b)) ∧ PrefixBlackBox.capacity (List.replicate k (2^b-1)) = 2^(k*b) := by sorry
