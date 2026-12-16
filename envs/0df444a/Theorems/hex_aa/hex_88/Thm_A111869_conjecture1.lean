-- Prove2me | Theorems.hex_aa.hex_88.Thm_A111869_conjecture1
-- name    : A111869.conjecture1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:50:57.375711+00:00
-- url     : https://prove2.me/theorems/aa8877f0-c2eb-5fe3-919b-d1076d0af272
-- title:
--   Corneth's Conjecture 1 for OEIS A111869: $a(p) = (p^2+1)/2$
-- statement:
--   For every odd prime $p$, $a(p) = (p^2+1)/2$: the least $k \ge 1$ with $p^2 \mid \binom{2k}{k}$ is $(p^2-1)/2 + 1$.
--
--   Source: OEIS [A111869](https://oeis.org/A111869), $a(n)$ = least $k \ge 1$ with $n^2 \mid \binom{2k}{k}$. David A. Corneth (15 August 2025) conjectured there that $a(p) = (p^2+1)/2$ for odd primes $p$ (Conjecture 1), a lower bound for $a(n)$ from the largest prime factor of $n$ (Conjecture 2), and $a(2^r) = 4^r - 1$ (Conjecture 3). Proof by Rasmus Østergaard, with assistance from ChatGPT, from mathlib's Kummer formula `Nat.factorization_choose`. Conjecture 1 was proved in Lean before, by KoaOkano (Left to Solve, open-math-agents PR 14572).
-- source:
--   David A. Corneth, conjectures in OEIS A111869 (Aug 15 2025), https://oeis.org/A111869

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.conjecture1 (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    IsLeast {k : ℕ | 0 < k ∧ p ^ 2 ∣ k.centralBinom} ((p ^ 2 - 1) / 2 + 1) := by sorry
