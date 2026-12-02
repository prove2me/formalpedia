-- Prove2me | Theorems.hex_89.hex_7b.Thm_Sierpinski1960_schinzel_divisor
-- name    : Sierpinski1960.schinzel_divisor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:13:43.181061+00:00
-- url     : https://prove2.me/theorems/897b5807-6a73-557f-829c-9320326c399c
-- title:
--   Schinzel's criterion relating $2^n+k$ and $k\cdot 2^n+1$
-- statement:
--   Let $k \ge 1$ be a natural number and let $P$ be an odd natural number. Suppose that for every integer $n\ge1$ the number $2^n+k$ has a prime divisor $q$ with $q \mid P$. Then for every integer $n \ge 1$ there is a prime $q$ with
--   $$q \mid P \qquad\text{and}\qquad q \mid k\cdot 2^n+1.$$
--
--   This is the criterion Sierpiński attributes to A. Schinzel: a finite set of primes covering the numbers $2^n+k$ also covers the numbers $k\cdot 2^n+1$. The note concludes that every $k\cdot 2^n+1$ is composite; the printed argument establishes the divisibility above, which gives compositeness whenever $k\cdot 2^n+1$ is not itself one of the primes dividing $P$.
--
--   **Formalization Note** "Has a prime divisor dividing $P$" is written as the existence of a prime $q$ with $q\mid P$ and $q\mid N$.
-- source:
--   W. Sierpinski, Sur un probleme concernant les nombres k*2^n+1, Elemente der Mathematik 15 (1960), 73-74, https://eudml.org/doc/140712 ; scan https://gdz.sub.uni-goettingen.de/id/PPN378850199_0015 p. 74, Schinzel's remark and its demonstration (stated in the form the printed argument establishes).

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

open Nat

namespace Sierpinski1960
theorem schinzel_divisor (k P : ℕ) (hk : 0 < k) (hP : Odd P)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ P ∧ p ∣ 2 ^ n + k) :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ P ∧ p ∣ k * 2 ^ n + 1 := by sorry
end Sierpinski1960
