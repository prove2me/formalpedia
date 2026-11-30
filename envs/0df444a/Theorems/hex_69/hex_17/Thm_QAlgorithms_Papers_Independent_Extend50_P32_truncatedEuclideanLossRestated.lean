-- Prove2me | Theorems.hex_69.hex_17.Thm_QAlgorithms_Papers_Independent_Extend50_P32_truncatedEuclideanLossRestated
-- name    : QAlgorithms.Papers.Independent.Extend50.P32.truncatedEuclideanLossRestated
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-29T09:55:31.040523+00:00
-- url     : https://prove2.me/theorems/691705ac-66f7-4de7-930b-eb52b2662fe9
-- title:
--   Theorem 4.10: Truncated Euclidean error, proof-bearing statement
-- statement:
--   Let $d\ge1$ and let $\alpha=(\alpha_1,\ldots,\alpha_d)$ be a nonincreasing probability vector with nonnegative entries. Draw an iid word of length $n$ with letter law $\alpha$ and let $\lambda$ be its weak-insertion RSK shape, padded to $d$ rows. For $1\le k\le d$, write $\lambda_{\le k}=\sum_{i=1}^k\lambda_i$, $\alpha_{\le k}=\sum_{i=1}^k\alpha_i$, $\alpha_{\ge k}=\sum_{i=k}^d\alpha_i$, and $\alpha_{>k}=\sum_{i=k+1}^d\alpha_i$. For $n\ge1$, put $\bar\lambda=\lambda/n$. Hellinger squared is $\sum_i(\sqrt{a_i}-\sqrt{b_i})^2$, chi-squared is $\sum_i(a_i-b_i)^2/b_i$, and KL is $\sum_i a_i\ln(a_i/b_i)$. The estimate is the first argument, zero-over-zero terms contribute zero, and positive estimated mass at zero true mass gives infinite divergence. A superscript $(k)$ retains only the first $k$ terms, without renormalization.
--
--   $$
--   \mathbb E\sum_{i=1}^k(\bar\lambda_i-\alpha_i)^2\le\frac{46k}{n}.
--   $$
--
--   This is the proof-bearing restatement of Theorem 1.9, not a distinct strengthening.
-- source:
--   Efficient quantum tomography II, arXiv:1612.00034v1, PDF p. 20, Theorem 4.10

import Definitions.hex_1c.hex_ef.Def_QAlgorithms_Papers_Independent_Extend50_P32

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal Matrix ComplexOrder Topology

namespace QAlgorithms.Papers.Independent.Extend50.P32

open QAlgorithms.Papers.Independent.Support50.P38 (wordMass tv)

-- For the density matrices below, the characteristic-polynomial identity
-- preserves all eigenvalues with multiplicity and is equivalent to unitary
-- diagonalization with these real eigenvalues. No accuracy is assumed.

open QAlgorithms.Papers.Independent.Gap20.P17 (HasSpectrum)

/-- Theorem 4.10, PDF p.20: exact restatement of Theorem 1.9. -/
theorem truncatedEuclideanLossRestated {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (alpha : Fin d → ℝ)
    (hAlpha : Learning.IsDistribution alpha) (hSorted : Antitone alpha)
    (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    swMean alpha n (fun s => l2 k (normalizedShapeRows n s) alpha) ≤ 46 * k / n := by sorry

end QAlgorithms.Papers.Independent.Extend50.P32

end
