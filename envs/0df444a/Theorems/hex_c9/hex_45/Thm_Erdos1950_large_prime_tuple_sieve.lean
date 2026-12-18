-- Prove2me | Theorems.hex_c9.hex_45.Thm_Erdos1950_large_prime_tuple_sieve
-- name    : Erdos1950.large_prime_tuple_sieve
-- status  : Proved
-- author  : @pets
-- created : 2026-12-07T00:48:04.505011+00:00
-- url     : https://prove2.me/theorems/c945bb2e-5d8c-5c25-9a0e-1456217b7a12
-- title:
--   Erdős (1950): pointwise upper bound for large shifted-prime tuples
-- statement:
--   Fix an integer k at least 2. For each natural x, put L = 1 + floor(log_2 x), with the binary logarithm of zero taken as zero. For any ordered distinct exponents a_i in [0,L), count the odd natural numbers n in [1,x] for which every n - 2^(a_i) is prime and exceeds the integer square root of x. Let D be the product of 2^(b-a)-1 over increasing pairs of chosen exponents a < b. Show that this count is at most A*x/L^k times the product of (1+B/p) over the distinct primes p dividing D, for constants A,B depending only on k. This is the remaining pointwise large-prime sieve estimate in the checked reduction of the odd moment.
-- source:
--   P. Erdős, On integers of the form 2^k + p and some related problems (1950), p. 116, Eq. (11), adapted to the subset of tuples with all shifted primes above sqrt(x) and a binary-log cutoff. https://www.renyi.hu/~p_erdos/1950-07.pdf

import Mathlib

namespace Erdos1950

open scoped BigOperators

theorem large_prime_tuple_sieve (k : ℕ) (hk : 2 ≤ k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (x : ℕ)
        (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      let N := ((Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0)).filter (fun n ↦
        (∀ i, (t i).val ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun j ↦
          2^j ≤ n ∧ Nat.Prime (n-2^j))) ∧
        ∀ i, x.sqrt < n-2^((t i).val))
      let S : Finset ℕ := Finset.univ.image (fun i ↦ (t i).val)
      let D : ℕ := ∏ ab ∈ (S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2), (2^(ab.2-ab.1)-1)
      (N.card : ℝ) ≤
        (A*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ D.primeFactors, (1+B/(p : ℝ)) := by
  sorry

end Erdos1950
