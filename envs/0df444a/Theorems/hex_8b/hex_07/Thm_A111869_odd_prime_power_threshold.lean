-- Prove2me | Theorems.hex_8b.hex_07.Thm_A111869_odd_prime_power_threshold
-- name    : A111869.odd_prime_power_threshold
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:50:55.282216+00:00
-- url     : https://prove2.me/theorems/8b078a46-10e9-5314-b7ce-f9f7de47e573
-- title:
--   Least $k$ with $p^r \mid \binom{2k}{k}$ for an odd prime $p$: $(p^r+1)/2$
-- statement:
--   For an odd prime $p$ and $r \ge 0$, the least $k \ge 1$ with $p^r \mid \binom{2k}{k}$ is $\lfloor p^r/2 \rfloor + 1 = (p^r+1)/2$.
--
--   Source: OEIS [A111869](https://oeis.org/A111869), $a(n)$ = least $k \ge 1$ with $n^2 \mid \binom{2k}{k}$. David A. Corneth (15 August 2025) conjectured there that $a(p) = (p^2+1)/2$ for odd primes $p$ (Conjecture 1), a lower bound for $a(n)$ from the largest prime factor of $n$ (Conjecture 2), and $a(2^r) = 4^r - 1$ (Conjecture 3). Proof by Rasmus Østergaard, with assistance from ChatGPT, from mathlib's Kummer formula `Nat.factorization_choose`. Conjecture 1 was proved in Lean before, by KoaOkano (Left to Solve, open-math-agents PR 14572).
-- source:
--   David A. Corneth, conjectures in OEIS A111869 (Aug 15 2025), https://oeis.org/A111869

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.odd_prime_power_threshold (p r : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    IsLeast {k : ℕ | 0 < k ∧ p ^ r ∣ k.centralBinom} (p ^ r / 2 + 1) := by sorry
