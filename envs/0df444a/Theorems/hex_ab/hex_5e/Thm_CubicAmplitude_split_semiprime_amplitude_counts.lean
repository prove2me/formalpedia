-- Prove2me | Theorems.hex_ab.hex_5e.Thm_CubicAmplitude_split_semiprime_amplitude_counts
-- name    : CubicAmplitude.split_semiprime_amplitude_counts
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:44:03.163709+00:00
-- url     : https://prove2.me/theorems/ab5e1b22-65df-52a1-b46f-9875698bab4f
-- title:
--   Three amplitude bounds for complete cubic sums on a split semiprime
-- statement:
--   Let $p$ and $q$ be distinct primes congruent to $1$ modulo $3$ and put $n=pq$. Let $C(t)$ count the unit frequencies $amod n$ for which the magnitude of
--   $$
--   W_n(a)=sum_{xmod n}exp(2pi i ax^3/n)
--   $$
--   is at least $t$. Then
--   $$
--   9C(sqrt n)ge 4arphi(n),qquad
--   3C(sqrt{3n})gearphi(n),qquad
--   9C(3sqrt n)gearphi(n).
--   $$
--   These exact finite inequalities give lower bounds for the three corresponding proportions of unit frequencies. [Deterministic amplitude grid](https://prove2.me/theorems/b9c9bf6d-b18f-5835-b621-51d5f4706049) · [Classical cubic period background](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11)
-- source:
--   A cubic wave at a random unit frequency, amplitude theorem (Lean handoff C1). Classical local periods: Berndt and Evans, Theorem 3.6, https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=11

import Mathlib
open scoped BigOperators

theorem CubicAmplitude.split_semiprime_amplitude_counts (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (hp : p % 3 = 1) (hq : q % 3 = 1) :
    let count := fun t : ℝ =>
      (Finset.univ.filter (fun u : (ZMod (p * q))ˣ =>
        t ≤ ‖∑ x : ZMod (p * q), ZMod.stdAddChar ((u : ZMod (p * q)) * x ^ 3)‖)).card
    4 * Nat.totient (p * q) ≤ 9 * count (Real.sqrt (p * q : ℝ)) ∧
    Nat.totient (p * q) ≤ 3 * count (Real.sqrt (3 * (p * q : ℝ))) ∧
    Nat.totient (p * q) ≤ 9 * count (3 * Real.sqrt (p * q : ℝ)) := by sorry
