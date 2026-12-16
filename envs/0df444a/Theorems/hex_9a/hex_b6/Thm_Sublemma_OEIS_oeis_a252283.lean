-- Prove2me | Theorems.hex_9a.hex_b6.Thm_Sublemma_OEIS_oeis_a252283
-- name    : Sublemma.OEIS.oeis_a252283
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:42.605061+00:00
-- url     : https://prove2.me/theorems/9ab6e846-6a4a-53ce-a3a7-03593d35c5e7
-- title:
--   A proposed characterization of primes by odd digit sums of powers
-- statement:
--   Let $s(p,k)$ be the odd part of the decimal digit sum of $p^k$. Is it true that a prime $p$ is either $2$ or $5$ exactly when, for every prime $q\ge5$, there exists a least positive $k$ with $q\mid s(p,k)$ and this first value satisfies $s(p,k)=q$?
-- source:
--   https://oeis.org/A252283

import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace Sublemma.OEIS
theorem oeis_a252283 :
  let s (p k : ℕ) : ℕ :=
    let d := (Nat.digits 10 (p ^ k)).sum
    d / 2 ^ (padicValNat 2 d)
  ∀ p : ℕ, p.Prime → ((∀ q : ℕ, q.Prime → 5 ≤ q →
    ∃ k : ℕ, 1 ≤ k ∧ q ∣ s p k ∧ (∀ j : ℕ, 1 ≤ j → j < k → ¬ q ∣ s p j) ∧ s p k = q) ↔ p = 2 ∨ p = 5) := by sorry
end Sublemma.OEIS
