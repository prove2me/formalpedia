-- Prove2me | Theorems.hex_5a.hex_c0.Thm_PrimeLocal_accepted_primes_eq_corrected_LSeries
-- name    : PrimeLocal.accepted_primes_eq_corrected_LSeries
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.217185+00:00
-- url     : https://prove2.me/theorems/5ac09965-c91e-5083-9b60-2b7810e95012
-- title:
--   Accepted prime bases give the coprime-to-30 L-series
-- statement:
--   For $\operatorname{Re}s>1$, the `tsum` of $\log p/(p^s-1)$ over accepted prime bases equals the coprime-to-30 von Mangoldt L-series. Accepted bases are true primes $p>5$, not arbitrary prime powers selected by a last-digit rule.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: PrimeLocal.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace PrimeLocal
/-- The von Mangoldt coefficients whose indices are coprime to `30`. -/
noncomputable def coprime30Lambda (n : ℕ) : ℂ :=
  if n.Coprime 30 then (Λ n : ℂ) else 0
end PrimeLocal

open PrimeLocal


theorem PrimeLocal.accepted_primes_eq_corrected_LSeries {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s := by sorry
