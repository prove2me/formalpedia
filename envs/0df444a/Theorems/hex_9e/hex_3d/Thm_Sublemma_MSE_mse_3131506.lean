-- Prove2me | Theorems.hex_9e.hex_3d.Thm_Sublemma_MSE_mse_3131506
-- name    : Sublemma.MSE.mse_3131506
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:50.822184+00:00
-- url     : https://prove2.me/theorems/9e3df305-48f0-5a64-b52d-3d173fd7932a
-- title:
--   Prime bounds from a sum and a gap between squares
-- statement:
--   If $2n$ is a sum of two primes, show there is a prime in $[n,2n-2]$, strictly above $n$ if $n$ is not prime. Also, if $n>0$, $n^2\le p<(n+1)^2<r<(n+2)^2$, $r$ is prime and $(p,q)$ contains no prime, prove $qn^2<p(n+2)^2$.
-- source:
--   https://math.stackexchange.com/questions/3131506

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_3131506 : (∀ n a b : ℕ, a.Prime → b.Prime → a+b = 2*n →
      ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ 2*n-2 ∧ (¬ n.Prime → n < p)) ∧
    (∀ n p q r : ℕ, 0 < n → n^2 ≤ p → p < (n+1)^2 →
      (n+1)^2 < r → r < (n+2)^2 → r.Prime →
      (∀ s : ℕ, p < s → s < q → ¬ s.Prime) →
      q*n^2 < p*(n+2)^2) := by sorry
end Sublemma.MSE
