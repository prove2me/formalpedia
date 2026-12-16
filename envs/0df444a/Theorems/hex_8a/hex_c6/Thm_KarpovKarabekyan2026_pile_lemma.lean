-- Prove2me | Theorems.hex_8a.hex_c6.Thm_KarpovKarabekyan2026_pile_lemma
-- name    : KarpovKarabekyan2026.pile_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:14:40.278191+00:00
-- url     : https://prove2.me/theorems/8ac65d9a-8d30-5345-93a9-b403788107db
-- title:
--   Lemma 2 (pile lemma): odd-displacement permutation plus offsets gives a CH profile (open)
-- statement:
--   If κ is a permutation of [2h] with t + κ(t) odd, w(t) = (t+κ(t)+1)/2, and offsets g_k satisfy (i) the weight multiset equals the multiset sum of the intervals [g_k, g_k + m_k) and (ii) g_k + M_k < g_(k+1) + M_(k+1), then (m_1, ..., m_T) is the pattern of a CH profile on [2h] whose k-th level has score h + g_k + M_k.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Lemma 2

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem pile_lemma (h T : ℕ) (κ : Equiv.Perm (Fin (2 * h)))
    (hκ : ∀ t : Fin (2 * h), Odd (((t : ℕ) + 1) + ((κ t : ℕ) + 1)))
    (m : Fin T → ℕ) (hpos : ∀ k, 0 < m k) (hsum : ∑ k, m k = 2 * h) (g : Fin T → ℤ)
    (hi : ∀ v : ℤ,
      (univ.filter (fun t : Fin (2 * h) =>
          (((((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 : ℕ) : ℤ) = v)).card =
        (univ.filter (fun k : Fin T => g k ≤ v ∧ v < g k + m k)).card)
    (hii : ∀ (k : ℕ) (hk : k + 1 < T),
      g ⟨k, by omega⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k), (m i : ℤ) <
        g ⟨k + 1, hk⟩ + ∑ i ∈ univ.filter (fun i : Fin T => i.val ≤ k + 1), (m i : ℤ)) :
    ∃ P : Profile 3 (2 * h), (∀ z, h < (P 1 z : ℕ) + 1 ↔ (P 2 z : ℕ) + 1 ≤ h) ∧
      pattern P = List.ofFn m ∧
      ∀ k : Fin T, (univ.filter (fun z => (bordaScore P z : ℤ) =
        h + g k + ∑ i ∈ univ.filter (fun i : Fin T => i ≤ k), (m i : ℤ))).card = m k := by
  sorry

end KarpovKarabekyan2026
