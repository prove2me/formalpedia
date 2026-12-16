-- Prove2me | Theorems.hex_bf.hex_9f.Thm_KarpovKarabekyan2026_families_a
-- name    : KarpovKarabekyan2026.families_a
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:15:40.856146+00:00
-- url     : https://prove2.me/theorems/bf9f61a1-cd29-51ed-8cd3-6c77c1aa2be6
-- title:
--   Lemma 6(a): if M_r >= u, a valid colouring with c(r) = A and all later levels B (open)
-- statement:
--   For positive even sizes with sum 4u and r with M_r >= u, there is a valid colouring with c(r) = A and c(k) = B for all k > r.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Lemma 6(a)

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem families_a (T u : ℕ) (m : Fin T → ℕ) (hpos : ∀ k, 0 < m k) (heven : ∀ k, Even (m k))
    (hsum : ∑ k, m k = 4 * u) (r : Fin T)
    (hr : u ≤ ∑ i ∈ univ.filter (fun i : Fin T => i ≤ r), m i) :
    ∃ c : Fin T → Bool, IsValidColouring m u c ∧ c r = true ∧ ∀ k, r < k → c k = false := by
  sorry

end KarpovKarabekyan2026
