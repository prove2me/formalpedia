-- Prove2me | Theorems.hex_5f.hex_58.Thm_Farhat2026_discard_lemma
-- name    : Farhat2026.discard_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:30:12.107486+00:00
-- url     : https://prove2.me/theorems/5f586d45-dd93-54b6-b505-5040495b5f34
-- title:
--   Lemma 3 (discard): with at most c extra copies, at least n - 37c bundles survive as disjoint triples of label sum 19
-- statement:
--   Let n agents receive bundles of at least three of 3n goods with integer labels in [0, 16] summing to 19n, every triple having label sum at least 19, and at most c extra copies. Then some set of at least n - 37c agents receive pairwise disjoint triples whose labels sum to exactly 19.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Lemma 3

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem discard_lemma {M : Type*} [Fintype M] [DecidableEq M] (n c : ℕ)
    (A : Fin n → Finset M) (ℓ : M → ℕ) (hM : Fintype.card M = 3 * n) (hℓ : ∀ g, ℓ g ≤ 16)
    (hsum : ∑ g, ℓ g = 19 * n) (hcost : copyCost A ≤ c) (h3 : ∀ a, 3 ≤ (A a).card)
    (h19 : ∀ a, (A a).card = 3 → 19 ≤ ∑ g ∈ A a, ℓ g) :
    ∃ R : Finset (Fin n), n ≤ R.card + 37 * c ∧
      (∀ a ∈ R, (A a).card = 3 ∧ ∑ g ∈ A a, ℓ g = 19) ∧
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (A a) (A b) := by
  sorry

end Farhat2026
