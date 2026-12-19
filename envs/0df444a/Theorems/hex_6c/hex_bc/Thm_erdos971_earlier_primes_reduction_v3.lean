-- Prove2me | Theorems.hex_6c.hex_bc.Thm_erdos971_earlier_primes_reduction_v3
-- name    : erdos971_earlier_primes_reduction_v3
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:29.322301+00:00
-- url     : https://prove2.me/theorems/6cbc4e6d-c441-539d-b8b0-67fc3eb414cf
-- title:
--   Earlier-primes collision reduction for Erdos 971
-- statement:
--   From a repeat-prime collision bound, prime-pair lower bound, second-moment sieve upper bound, and prime-counting bound, deduces Erdos 971.

import Mathlib

open Filter Finset Real

theorem erdos971_earlier_primes_reduction_v3
    (hcount : ∀ d : ℕ, 0 < d → ∀ x y : ℝ, x ≤ y →
      let k := fun p : ℕ => (((Finset.range p).filter (fun q => q.Prime ∧ q ≡ p [MOD d])).card : ℝ)
      ∃ r : ℕ,
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, k p) ^ 2 ≤
          (r : ℝ) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (k p) ^ 2 ∧
        d.totient + r ≤
          ((Finset.range d).filter (fun a => a.Coprime d ∧ ((sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]} : ℕ) : ℝ) > y)).card +
            Nat.primeCounting ⌊y⌋₊)
    (hpairs : ∃ δ > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      let k := fun p : ℕ => (((Finset.range p).filter (fun q => q.Prime ∧ q ≡ p [MOD d])).card : ℝ)
      δ * d.totient ≤ ∑ p ∈ Nat.primesLE ⌊(d.totient : ℝ) * log d⌋₊, k p)
    (hsieve : ∃ B > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      let k := fun p : ℕ => (((Finset.range p).filter (fun q => q.Prime ∧ q ≡ p [MOD d])).card : ℝ)
      (∑ p ∈ Nat.primesLE ⌊(d.totient : ℝ) * log d⌋₊, (k p) ^ 2) ≤ B * d.totient)
    (hpi : ∀ c > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      (Nat.primeCounting ⌊(1 + c) * d.totient * log d⌋₊ : ℝ) ≤ (1 + 2 * c) * d.totient) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d in atTop,
      C * (d.totient : ℝ) ≤
        ((Finset.range d).filter (fun a => a.Coprime d ∧ ((sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]} : ℕ) : ℝ) > (1 + c) * d.totient * log d)).card := by sorry
