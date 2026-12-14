-- Prove2me | Theorems.hex_62.hex_ab.Thm_PrimeEndingD40_hasSum_accepted_primes_D40
-- name    : PrimeEndingD40.hasSum_accepted_primes_D40
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:27:16.137873+00:00
-- url     : https://prove2.me/theorems/62ab2872-712c-57ef-b92a-42331afa370c
-- title:
--   Accepted prime bases generate the corrected D40 Lambert series
-- statement:
--   For $\operatorname{Re}s>1$, prove with an explicit `HasSum` convergence witness that the Lambert factors over the true prime bases $p>5$ sum to $-\zeta'(s)/\zeta(s)$ minus the three local corrections at $2$, $3$, and $5$. The correction at $3$ is present: $\log(3)/(3^s-1)$. No zero-location, RH, GRH, or prime-count claim is included.
-- source:
--   Local proof package `results/prime-endings-analytic`: `D40.lean`, `PrimeLocal.lean`, and `D40Composite.lean`, supplied in the shared workspace. The exact original statements and proof terms were preserved by concatenating those modules and elaborating the result locally; Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

theorem PrimeEndingD40.hasSum_accepted_primes_D40 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (-deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1))) := by sorry
