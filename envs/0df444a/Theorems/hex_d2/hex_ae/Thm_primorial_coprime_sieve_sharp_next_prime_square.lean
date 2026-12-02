-- Prove2me | Theorems.hex_d2.hex_ae.Thm_primorial_coprime_sieve_sharp_next_prime_square
-- name    : primorial_coprime_sieve_sharp_next_prime_square
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T12:54:15.752597+00:00
-- url     : https://prove2.me/theorems/d2ae030c-c534-5809-a38c-7f41d3f90b8c
-- title:
--   Sharp cutoff for a coprimality sieve at the next prime square
-- statement:
--   If the prime support of W consists precisely of the primes at most B and q is the next prime, every survivor 1<m<q² is prime, and q² itself is a composite survivor.
-- source:
--   Auxiliary for exact coprimality sieves and the inverse Hilbert prime window https://prove2.me/theorems/13cba633-d5b9-5ddb-8964-5b8852e2c62e.

import Mathlib

theorem primorial_coprime_sieve_sharp_next_prime_square (B W : ℕ) (hW : ∀ p : ℕ, p.Prime → (p ∣ W ↔ p ≤ B))
    (q : ℕ) (hq : q.Prime) (hnext : B < q)
    (hfirst : ∀ p : ℕ, p.Prime → B < p → q ≤ p) :
    (∀ m : ℕ, 1 < m → m < q^2 → m.Coprime W → m.Prime) ∧
    ((q^2).Coprime W ∧ ¬(q^2).Prime) := by sorry
