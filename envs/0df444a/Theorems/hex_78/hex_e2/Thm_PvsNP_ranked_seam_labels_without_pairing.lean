-- Prove2me | Theorems.hex_78.hex_e2.Thm_PvsNP_ranked_seam_labels_without_pairing
-- name    : PvsNP.ranked_seam_labels_without_pairing
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T04:39:29.471252+00:00
-- url     : https://prove2.me/theorems/78e2f5e4-f207-5e53-99e9-e2077349b4da
-- title:
--   Ruling out same-rank mismatches identifies the complete ordered label streams
-- statement:
--   Let two finite sets of occupied slots have equal cardinality. Label each slot and define its event rank as the number of occupied slots strictly before it. Assume any two occupied slots on opposite sides with the same event rank have equal labels. Prove that the two finite sets of rank-label pairs are equal. This allows each incompatibility in equal-length projected streams to be exhibited by two individual positions, even if an explicit pairing of all occupied slots would be too large.
-- source:
--   Fixed-alternation rank checks for compressed native crossing histories.

import Mathlib

set_option autoImplicit false

theorem PvsNP.ranked_seam_labels_without_pairing {Label : Type*} [DecidableEq Label]
    (left right : Finset ℕ) (leftLabel rightLabel : ℕ → Label)
    (sameSize : left.card = right.card) :
    let rank := fun (positions : Finset ℕ) (point : ℕ) => (positions.filter (· < point)).card
    (∀ i ∈ left, ∀ j ∈ right, rank left i = rank right j → leftLabel i = rightLabel j) →
    left.image (fun i => (rank left i, leftLabel i)) =
      right.image (fun j => (rank right j, rightLabel j)) := by sorry
