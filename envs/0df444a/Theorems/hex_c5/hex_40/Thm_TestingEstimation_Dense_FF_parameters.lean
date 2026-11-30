-- Prove2me | Theorems.hex_c5.hex_40.Thm_TestingEstimation_Dense_FF_parameters
-- name    : TestingEstimation.Dense.FF.parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:33.787533+00:00
-- url     : https://prove2.me/theorems/c5406627-8dfd-4751-9121-3860c9f9a7b0
-- title:
--   Parameter choice for the subsampling theorem
-- statement:
--   There is an absolute constant $c\ge1$ such that for all integers $k\ge2$, $Q\ge1$ and real $0<\theta<1$, writing $L=\log_2(Qk^2/\theta)$ and $N=\lceil c\,k^{12}\theta^{-6}L^2\rceil$, there are integers $T,\sigma$ with $2\le T\le N$, $\sigma\ge1$ and
--
--   $$\frac{k^2}{T}\le\theta,\quad 2k\Big(\frac\theta k+\frac{k^2}{\sigma}\Big)\le4\theta,\quad 2NQ\,e^{-2(\theta/k)^2\sigma/k^2}\le\theta,\quad\frac{2k^2}{N}\le\theta,$$
--   $$Q^{T\sigma}e^{-2\theta^2N/k^2}\le\theta,\quad\frac{kT\sigma}{N}\le\theta,\quad\frac{k^2}{N}\le\theta,$$
--
--   and, for every real $n\ge c^2k^{24}\theta^{-13}L^4$, also $N^2/n\le4\theta$.
--
--   These are the numerical conditions under which the error terms of the i.i.d. subsampling bound and of the transfer to uniform subsets are each of order $\theta$; one may take $T=\lceil k^2/\theta\rceil$ and $\sigma=\lceil k^3/\theta+k^4\theta^{-2}\ln(2NQ/\theta)\rceil$.
--
--   **Formalization Note** `logTwo` is the base-2 logarithm of the platform definitions.
-- source:
--   Carenini et al. (STOC 2027 #583), Theorem 3 parameters (p. 16); BCCFM arXiv:2608.00203, proof of Theorem 3.3 (p. 7)

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem parameters : ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, 2 ≤ k → ∀ Q : ℕ, 1 ≤ Q →
    ∀ θ : ℝ, 0 < θ → θ < 1 →
    let L : ℝ := logTwo ((Q:ℝ) * (k:ℝ) ^ 2 / θ)
    let N : ℕ := ⌈c * (k:ℝ) ^ 12 * (θ ^ 6)⁻¹ * L ^ 2⌉₊
    ∃ T σ : ℕ, 2 ≤ T ∧ T ≤ N ∧ 1 ≤ σ ∧
      (k:ℝ) ^ 2 / T ≤ θ ∧
      2 * k * (θ / k + (k:ℝ) ^ 2 / σ) ≤ 4 * θ ∧
      2 * N * (Q:ℝ) * Real.exp (-2 * (θ / k) ^ 2 * σ / (k:ℝ) ^ 2) ≤ θ ∧
      2 * (k:ℝ) ^ 2 / N ≤ θ ∧
      (Q:ℝ) ^ (T * σ) * Real.exp (-2 * θ ^ 2 * N / (k:ℝ) ^ 2) ≤ θ ∧
      (k:ℝ) * T * σ / N ≤ θ ∧
      (k:ℝ) ^ 2 / N ≤ θ ∧
      ∀ n : ℝ, c ^ 2 * (k:ℝ) ^ 24 * (θ ^ 13)⁻¹ * L ^ 4 ≤ n → (N:ℝ) ^ 2 / n ≤ 4 * θ := by sorry

end TestingEstimation.Dense.FF
