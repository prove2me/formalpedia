-- Prove2me | Theorems.hex_69.hex_4c.Thm_QuantumLTF_Membership_Supplement_place_comparator_scratch
-- name    : QuantumLTF.Membership.Supplement.place_comparator_scratch
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:20:47.000586+00:00
-- url     : https://prove2.me/theorems/694c2e05-9505-5a2c-b97b-0bfc07f12d75
-- title:
--   Disjoint scratch registers for the physical component comparator
-- statement:
--   Split an allocated wire block into a decoder register, two comparator work registers and two single-bit flags. The images are disjoint and the decoder occupies the original prefix.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

theorem QuantumLTF.Membership.Supplement.place_comparator_scratch (main p a total : ℕ) (place : Fin (main+p+a+2) ↪ Fin total) :
    ∃ (post : Fin main ↪ Fin total) (work : Fin p ↪ Fin total)
      (anc : Fin a ↪ Fin total) (one temp : Fin total),
      (∀ i, post i ∈ Set.range place) ∧ (∀ i, work i ∈ Set.range place) ∧
      (∀ i, anc i ∈ Set.range place) ∧ one ∈ Set.range place ∧ temp ∈ Set.range place ∧
      (∀ i, work i ∉ Set.range post) ∧ (∀ i, anc i ∉ Set.range post) ∧
      one ∉ Set.range post ∧ temp ∉ Set.range post ∧
      (∀ i j, work i ≠ anc j) ∧ one ∉ Set.range work ∧ temp ∉ Set.range work ∧
      (∀ j, temp ≠ anc j) ∧ one ≠ temp ∧
      ∀ i, post i = place (((i.castAdd p).castAdd a).castAdd 2) := by sorry
