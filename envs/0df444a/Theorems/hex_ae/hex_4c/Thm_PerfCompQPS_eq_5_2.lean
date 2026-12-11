-- Prove2me | Theorems.hex_ae.hex_4c.Thm_PerfCompQPS_eq_5_2
-- name    : PerfCompQPS.eq_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:34.396719+00:00
-- url     : https://prove2.me/theorems/ae4c2984-1f27-5364-acf7-d8ade29bdc26
-- title:
--   Equation (5.2): every valid label has 1/4 ≤ α < 1/2, 0 < β ≤ 1/4, α + αβ = (m + 2^{hd})/2^{k+1} ≤ 2α < 1
-- statement:
--   For all $h,d\in\mathbb N$, with $\ell=(h+1)d+1$, and every integer $m$ with $2^{hd+2}\le m<2^\ell$, let $k$ be the bit length of $m$, $\alpha=m/2^{k+1}$ and $\beta=2^{hd}/m$. Then $2^{k-1}\le m<2^k$, $hd+3\le k\le\ell$, $\alpha\beta=2^{hd-k-1}$, $1/4\le\alpha<1/2$, $0<\beta\le1/4$ and $\alpha+\alpha\beta=(m+2^{hd})/2^{k+1}\le2\alpha<1$.
--
--   Differences from the source:
--   - generalization: h the number of Hadamard gates of V_x and d = w + 3 → all natural numbers h, d; reason: the inequalities are arithmetic in h, d and m
--   - encoding: an integer m represented with ℓ bits → a natural number m (bit length Nat.size m); reason: valid labels are positive
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Equation (5.2) (Section 5.2, PDF 19), p. 19

import Definitions.hex_15.hex_b1.Def_PerfCompQPS_KMatrix

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Equation (5.2) (p. 19): for every valid `m`, `2^{hd+2} ≤ m < 2^ℓ` with `ℓ = (h + 1)d + 1`, and its
bit length `k`: `2^{k−1} ≤ m < 2^k`, `hd + 3 ≤ k ≤ ℓ`, `αβ = 2^{hd−k−1}`, `1/4 ≤ α < 1/2`,
`0 < β ≤ 1/4` and `α + αβ = (m + 2^{hd})/2^{k+1} ≤ 2α < 1`. -/
theorem eq_5_2 (h d m : ℕ) (hm1 : 2 ^ (h * d + 2) ≤ m) (hm2 : m < 2 ^ ((h + 1) * d + 1)) :
    2 ^ (Nat.size m - 1) ≤ m ∧ m < 2 ^ Nat.size m ∧
    h * d + 3 ≤ Nat.size m ∧ Nat.size m ≤ (h + 1) * d + 1 ∧
    alphaOf m * betaOf h d m = (2 : ℝ) ^ ((h * d : ℤ) - Nat.size m - 1) ∧
    1 / 4 ≤ alphaOf m ∧ alphaOf m < 1 / 2 ∧ 0 < betaOf h d m ∧ betaOf h d m ≤ 1 / 4 ∧
    alphaOf m + alphaOf m * betaOf h d m = ((m : ℝ) + 2 ^ (h * d)) / 2 ^ (Nat.size m + 1) ∧
    alphaOf m + alphaOf m * betaOf h d m ≤ 2 * alphaOf m ∧ 2 * alphaOf m < 1 := by sorry

end PerfCompQPS
