-- Prove2me | Theorems.hex_8f.hex_06.Thm_NoisyStorageOT_lemma_4
-- name    : NoisyStorageOT.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:51.713137+00:00
-- url     : https://prove2.me/theorems/8f06f124-79a3-5df1-92c5-cf33e9996693
-- title:
--   Lemma 4 (corrected: $p\ge0$): $\tfrac1{2^n}\prod_i(1+p_i)\le p^{\log(4/3)n}$ for $\tfrac12\le p_i\le1$ with $\prod_ip_i\le p^n$
-- statement:
--   Let $n\ge0$, $p\ge0$ and $p_1,\dots,p_n\in[\tfrac12,1]$ with $\prod_{i=1}^np_i\le p^n$. Then
--   $$\frac1{2^n}\prod_{i=1}^n(1+p_i)\le p^{\log_2(4/3)\,n}.$$
--
--   Differences from the source:
--   - correction: for any $\tfrac12\le p_i\le1$ with $\prod_ip_i\le p^n$ ($p$ unrestricted) → additional hypothesis $0\le p$; reason: the real power $p^{\log(4/3)n}$ is undefined for $p<0$; counterexample to the unrestricted reading: $n=2$, $p=-1$, $p_1=p_2=1$ satisfy $\prod p_i=1\le p^2$ while $\tfrac14\cdot4=1$ and $(-1)^{2\log_2(4/3)}$ is not a real number (Lean's `rpow` gives $\cos(2\pi\log_2(4/3))\approx-0.86$); in the paper's use $p=\Delta_{\max}\ge\tfrac12$, so no application is excluded
--   - reading: $\log(4/3)$ → $\log_2(4/3)$; reason: logarithms are base 2 throughout the paper (binary entropy, Lemma 4's proof needs $p^{-\lambda}+p^{1-\lambda}=2$ at $p=1/2$)
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Lemma 4

import Mathlib

/-!
# NoisyStorageOT.lemma_4

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Lemma 4 (p. 9).

"Lemma 4 For any `½ ≤ p_i ≤ 1` with `∏_{i=1}^n p_i ≤ p^n`, we have
`(1/2^n) ∏_{i=1}^n (1 + p_i) ≤ p^{log(4/3) n}`. (A2)"

`log` is base 2 (`λ = log(4/3)` satisfies `p^{−λ} + p^{1−λ} = 2` at `p = 1/2`, as the proof uses);
the real power needs `p ≥ 0`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem lemma_4 (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (q : Fin n → ℝ)
    (hq : ∀ i, 1 / 2 ≤ q i ∧ q i ≤ 1) (hprod : ∏ i, q i ≤ p ^ n) :
    (1 / 2 ^ n : ℝ) * ∏ i, (1 + q i) ≤ p ^ (Real.logb 2 (4 / 3) * (n : ℝ)) := by sorry

end NoisyStorageOT
