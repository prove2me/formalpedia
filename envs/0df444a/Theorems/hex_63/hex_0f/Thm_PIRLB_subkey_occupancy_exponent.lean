-- Prove2me | Theorems.hex_63.hex_0f.Thm_PIRLB_subkey_occupancy_exponent
-- name    : PIRLB.subkey_occupancy_exponent
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T16:44:38.658329+00:00
-- url     : https://prove2.me/theorems/630f7a79-4073-5779-9c87-6be5650af372
-- title:
--   An exponential estimate for the subkey moment bound
-- statement:
--   Suppose $n,k>0$, $k\le n/3$, and $2t\le n$. There is a positive integer $m$ for which $$2^t\left(\frac{1+\exp(-mk/n)}{2}\right)^n\le (2^{-3k/20})^m.$$ The choice $m=\lceil 2n/k\rceil$ suffices.
-- source:
--   Auxiliary lemma for an alternative proof of Hoover, Persiano and Yeo, Lemma 4.12, https://axhoover.com/papers/hpy26.pdf#page=40

import Mathlib

namespace PIRLB

theorem subkey_occupancy_exponent {n k t : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : 2 * t ≤ n) (hkn : (k : ℝ) ≤ (n : ℝ) / 3) :
    ∃ m : ℕ, 0 < m ∧
      (2 : ℝ) ^ t * ((1 + Real.exp (-((m : ℝ) * k / n))) / 2) ^ n ≤
        ((2 : ℝ) ^ (-(0.15 * (k : ℝ)))) ^ m := by sorry

end PIRLB
