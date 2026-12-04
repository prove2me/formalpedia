-- Prove2me | Theorems.hex_a5.hex_46.Thm_LefebvreLemmas_comb_exists_coprime_pair_of_card_gt
-- name    : LefebvreLemmas.comb_exists_coprime_pair_of_card_gt
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:04.461481+00:00
-- url     : https://prove2.me/theorems/a546840d-b4c5-5257-9143-13bb6bf84823
-- title:
--   Coprime pair pigeonhole
-- statement:
--   If $S \subseteq \{1,\dots,2n\}$ and $|S| > n$, then $S$ contains distinct $a \neq b$ with $\gcd(a,b)=1$ (indeed two consecutive integers).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: claim attributed to Erdős, Aigner and Ziegler, Proofs from THE BOOK, chapter "Pigeon-hole and double counting".

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_exists_coprime_pair_of_card_gt (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n)) (hcard : n < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Nat.Coprime a b := by sorry
end LefebvreLemmas
