-- Prove2me | Theorems.hex_b8.hex_eb.Thm_ZetaMap_lastDigit_primes_LSeries
-- name    : ZetaMap.lastDigit_primes_LSeries
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:42:07.238969+00:00
-- url     : https://prove2.me/theorems/b8eb4f14-786a-5666-85bd-68d9768070e3
-- title:
--   Prime powers in each last digit and the L-functions mod 10
-- statement:
--   For $a$ coprime to $10$ and $\operatorname{Re}s>1$: $\sum_{n\equiv a\ (10)}\Lambda(n)\,n^{-s}=-\tfrac14\sum_{\chi\bmod10}\chi(a)^{-1}\,L'(\chi,s)/L(\chi,s)$.
-- source:
--   mfala22ss, The decimal sieve through the zeta function (note, 2026); general versions in Mathlib (Mathlib/NumberTheory/LSeries, EulerProduct, DirichletCharacter); Mathlib `ArithmeticFunction.vonMangoldt.LSeries_residueClass_eq`

import Mathlib

open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMap
theorem lastDigit_primes_LSeries {a : ℕ} (ha : a.Coprime 10) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if n % 10 = a % 10 then (Λ n : ℂ) else 0) s =
      -(1 / 4) * ∑ χ : DirichletCharacter ℂ 10,
        χ (a : ZMod 10)⁻¹ * (deriv (LFunction χ) s / LFunction χ s) := by sorry
end ZetaMap
