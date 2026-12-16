-- Prove2me | Theorems.hex_ae.hex_9d.Thm_KarpovKarabekyan2026_corollary_1
-- name    : KarpovKarabekyan2026.corollary_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T15:42:33.179116+00:00
-- url     : https://prove2.me/theorems/ae9d5065-f39a-5bd7-93aa-af66306c3846
-- title:
--   Corollary 1: for n >= 2, L is attainable iff gcd(L) divides n m(m+1)/2 (open)
-- statement:
--   For n >= 2 and a sequence L of positive integers with sum m >= 2, L is the pattern of some profile of n linear ballots iff gcd(m_1, ..., m_T) divides n m (m+1)/2.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Corollary 1

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem corollary_1 (n : ℕ) (hn : 2 ≤ n) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hm : 2 ≤ L.sum) :
    Attainable n L ↔ listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  sorry

end KarpovKarabekyan2026
