-- Prove2me | Theorems.hex_63.hex_e0.Thm_QuantumLTF_Membership_Supplement_place_exact_comparator_scratch
-- name    : QuantumLTF.Membership.Supplement.place_exact_comparator_scratch
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:26.645371+00:00
-- url     : https://prove2.me/theorems/63e0b450-e2df-5f3a-a226-b7b0fcc8f5ad
-- title:
--   Physical placement of the decoder, comparator work, and two flags
-- statement:
--   Physical placement of the decoder, comparator work, and two flags.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

open Classical in
theorem QuantumLTF.Membership.Supplement.place_exact_comparator_scratch (main p a total : ℕ) (place : Fin (main+p+a+2) ↪ Fin total) :
    ∃ (post : Fin main ↪ Fin total) (work : Fin p ↪ Fin total)
      (anc : Fin a ↪ Fin total) (one temp : Fin total),
      (∀ i, post i ∈ Set.range place) ∧ (∀ i, work i ∈ Set.range place) ∧
      (∀ i, anc i ∈ Set.range place) ∧ one ∈ Set.range place ∧ temp ∈ Set.range place ∧
      (∀ i, work i ∉ Set.range post) ∧ (∀ i, anc i ∉ Set.range post) ∧
      one ∉ Set.range post ∧ temp ∉ Set.range post ∧
      (∀ i j, work i ≠ anc j) ∧ one ∉ Set.range work ∧ temp ∉ Set.range work ∧
      (∀ j, temp ≠ anc j) ∧ (∀ j, one ≠ anc j) ∧ one ≠ temp ∧
      ∀ i, post i = place (((i.castAdd p).castAdd a).castAdd 2) := by sorry
