-- Prove2me | Theorems.hex_87.hex_bf.Thm_PiPower_large_prime_of_approximation
-- name    : PiPower.large_prime_of_approximation
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:15.71659+00:00
-- url     : https://prove2.me/theorems/87bfeccd-bea9-5b60-920b-b5916b0dddaf
-- title:
--   Large prime factors of good approximation denominators
-- statement:
--   Given $B$ and $\delta>0$, every sufficiently large denominator $q$ admitting an integer $p$ with $|\pi-p/q|\le q^{-(1+\delta)}$ has a prime factor exceeding $B$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L54-L69

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.large_prime_of_approximation (B : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-(1 + δ)) →
      ∃ r ∈ q.primeFactors, B < r := by sorry
