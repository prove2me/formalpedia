-- Prove2me | Theorems.hex_d1.hex_98.Thm_Helfgott_log_prod_primeSetRq_le_book
-- name    : Helfgott.log_prod_primeSetRq_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T03:04:07.707412+00:00
-- url     : https://prove2.me/theorems/d1983795-6176-527f-b964-31fab534aaa6
-- title:
--   Primorial bound for regionS (regulator)
-- statement:
--   For R >= 0 and q >= 1, the product of primes p <= R together with the primes dividing q satisfies log P <= log q + 1.039 R.
-- source:
--   calr3/ternary-goldbach MinorArcs/LSQuot3, theorem log_prod_primeSetRq_le.

import Mathlib
open BigOperators Real Finset Nat Set

namespace Helfgott

theorem log_prod_primeSetRq_le_book {R : ℝ} (hR : 0 ≤ R) {q : ℕ} (hq : 1 ≤ q) :
    Real.log (∏ p ∈ (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime ∪ q.primeFactors, p : ℕ)
      ≤ Real.log q + 1.039 * R := by sorry

end Helfgott
