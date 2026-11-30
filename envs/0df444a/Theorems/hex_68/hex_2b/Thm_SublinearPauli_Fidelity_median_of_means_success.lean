-- Prove2me | Theorems.hex_68.hex_2b.Thm_SublinearPauli_Fidelity_median_of_means_success
-- name    : SublinearPauli.Fidelity.median_of_means_success
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:54.293333+00:00
-- url     : https://prove2.me/theorems/682b41a8-f1d9-5850-bb1f-7f58b0858ee6
-- title:
--   Median-of-means amplification with Chebyshev batches
-- statement:
--   Let $R$ be a finite set with a probability law $P$ ($P\ge0$, $\sum_rP(r)=1$), let $Y:R\to\mathbb R$ have mean $\mu=\sum_rP(r)Y(r)$ and variance $\sum_rP(r)(Y(r)-\mu)^2\le V$. Let $\varepsilon>0$, $0<\delta<1$, and let $b\ge1$ be an integer with $3V\le b\varepsilon^2$. Draw an array $(r_{ij})$, $i<k$, $j<b$, of independent records with law $P$, where
--   $$k=2\lceil 9\log(1/\delta)\rceil+1,$$
--   and let $\hat\mu$ be the median of the $k$ batch means $\frac1b\sum_{j}Y(r_{ij})$. Then
--
--   $$\Pr\big[|\hat\mu-\mu|\le\varepsilon\big]\ge1-\delta.$$
--
--   By Chebyshev's inequality each batch mean misses by more than $\varepsilon$ with probability at most $V/(b\varepsilon^2)\le\frac13$; the median misses only if at least half of the batches miss, which has probability at most $e^{-k/18}\le\delta$.
--
--   **Formalization Note** The probability is the finite sum of the product weights $\prod_{i,j}P(r_{ij})$ over the success event; the median is the published `ClassicalShadow.Linear.median` (middle entry of the sorted list).
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Theorem 1, p.12 (Chebyshev with n = 3A_N/ε² and Median-of-Means amplification)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Median-of-means amplification (proof of Theorem 1, p.12): if one record has law `P`, the
statistic `Y` has mean `μ` and variance at most `V`, and `3V ≤ b ε²`, then the median of
`k = 2⌈9 log(1/δ)⌉ + 1` independent means of `b` independent records is within `ε` of `μ`
with probability at least `1 − δ`. -/
theorem median_of_means_success {R : Type} [Fintype R] (P : R → ℝ) (hP0 : ∀ r, 0 ≤ P r)
    (hP1 : ∑ r, P r = 1) (Y : R → ℝ) (μ V ε δ : ℝ) (hμ : ∑ r, P r * Y r = μ)
    (hV : ∑ r, P r * (Y r - μ) ^ 2 ≤ V) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (b : ℕ) (hb : 0 < b) (hbV : 3 * V ≤ (b : ℝ) * ε ^ 2) :
    1 - δ ≤ ∑ ω : Fin (numBlocks δ) → Fin b → R, (∏ i, ∏ j, P (ω i j)) *
      (if |median (fun i => (1 / (b : ℝ)) * ∑ j, Y (ω i j)) - μ| ≤ ε then 1 else 0) := by sorry

end SublinearPauli.Fidelity
