-- Prove2me | Theorems.hex_85.hex_0c.Thm_PiPower_smooth_covering
-- name    : PiPower.smooth_covering
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-03T22:45:50.71314+00:00
-- url     : https://prove2.me/theorems/850cab4a-5f00-5027-a711-a3a7875a23e4
-- title:
--   Covering a denominator by a nearby power
-- statement:
--   Write $q=\prod_{r\in S}r^{e_r}$ for a finite set of primes and let $P=\prod_{r\in S}r$. For each positive integer $J$, set $k=1+\lfloor(\sum e_r)/J\rfloor$. There is an integer $1\le B\le P^J$ with $q\mid B^k$ and $q\le B^k\le qP^k$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L43-L52

import Mathlib

theorem PiPower.smooth_covering (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (e : ℕ → ℕ) (J : ℕ) (hJ : 0 < J) :
    let q := ∏ r ∈ S, r ^ e r
    let P := ∏ r ∈ S, r
    let k := (∑ r ∈ S, e r) / J + 1
    ∃ B : ℕ, 1 ≤ B ∧ B ≤ P^J ∧ q ∣ B^k ∧ q ≤ B^k ∧ B^k ≤ q*P^k := by sorry
