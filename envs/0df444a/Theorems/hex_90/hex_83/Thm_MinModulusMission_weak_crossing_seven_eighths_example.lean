-- Prove2me | Theorems.hex_90.hex_83.Thm_MinModulusMission_weak_crossing_seven_eighths_example
-- name    : MinModulusMission.weak_crossing_seven_eighths_example
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T21:48:26.627886+00:00
-- url     : https://prove2.me/theorems/908364b1-503c-489a-bf5a-eaf9573cb098
-- title:
--   Weak crossing allows seven eighths of the cube to be blocked
-- statement:
--   There is a family $F$ of disjoint set pairs $(P,Q)$ on three coordinates, with $P\ne\varnothing$ and $|Q|\le |P|+1$, such that every distinct pair of members $r,s$ satisfies
--   $$|P_r|-|Q_r|\le |P_s|-|Q_s|\quad\Longrightarrow\quad Q_r\cap P_s\ne\varnothing,$$
--   but exactly seven of the eight cube rows contain some $P$ while avoiding the corresponding $Q$. Hence these weak crossing hypotheses alone cannot imply blocked density at most $13/15$, the uniform constant needed by the one-direction full-coset argument for four-cycles. This is an obstruction to that strengthening, not a counterexample to the min-modulus conjecture.
-- source:
--   Exact finite family, 2026-10-15.

import Mathlib

theorem MinModulusMission.weak_crossing_seven_eighths_example :
    ∃ F : Finset (Finset (Fin 3) × Finset (Fin 3)),
      (∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1) ∧
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s →
        (r.1.card : ℤ) - r.2.card ≤ (s.1.card : ℤ) - s.2.card → (r.2 ∩ s.1).Nonempty) ∧
      ((Finset.univ : Finset (Finset (Fin 3))).filter
        (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card = 7 := by sorry
