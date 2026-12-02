-- Prove2me | Theorems.hex_d7.hex_ed.Thm_CohenSelfridge1975_example_113921
-- name    : CohenSelfridge1975.example_113921
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:42:52.885957+00:00
-- url     : https://prove2.me/theorems/d7ede2b6-be2e-563d-a536-61a56750fd30
-- title:
--   The example $113921 = p - 2^{141}$
-- statement:
--   1. $113921+2^{141}$ is prime, so $113921=p-2^{141}$ with $p$ prime.
--   2. For every $n<141$, neither $113921+2^n$ nor $|113921-2^n|$ is prime.
--
--   Thus $141$ is the least $n$ for which $113921+2^n$ or $|113921-2^n|$ is prime, as stated in Cohen and Selfridge (1975).
--
--   **Formalization Note** The absolute value is `Int.natAbs` of the integer $113921-2^n$.
-- source:
--   F. Cohen, J. L. Selfridge, Not every number is the sum or difference of two prime powers, Math. Comp. 29 (1975), 79-81, DOI 10.1090/S0025-5718-1975-0376583-0, https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0376583-0/ abstract and p. 79 (the case M = 113921).

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.Basic

namespace CohenSelfridge1975
theorem example_113921 :
    (113921 + 2 ^ 141).Prime ∧
      ∀ n : ℕ, n < 141 → ¬ (113921 + 2 ^ n).Prime ∧ ¬ ((113921 : ℤ) - 2 ^ n).natAbs.Prime := by sorry
end CohenSelfridge1975
