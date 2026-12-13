-- Prove2me | Theorems.hex_c9.hex_1d.Thm_VSPSqrt_proposition_7_1
-- name    : VSPSqrt.proposition_7_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:43:27.782511+00:00
-- url     : https://prove2.me/theorems/c91d81ce-2b49-5610-a9a5-bbbab1fd8a46
-- title:
--   Proposition 7.1 — polynomial moment bounds
-- statement:
--   Let $\varphi$ be a bulk density on $\mathbb R^N$ with $\varphi\le e^\sigma$, $\sigma\ge0$, and $\varphi\gamma_N$ of class $\mathrm{SG}(B_1)$. Let $R=\max\{2(B_1+1),128\}$.
--
--   1. For every real $\mu\ge1$, with $\Sigma=\sigma+2\mu^2+\mu$, and every integer $1\le k\le\mu$,
--   $$\Theta_k(\mu/k)\le R^k(\mu/k)^{1/2}\,\Sigma^{(k-1)/2}.$$
--   2. For every integer $k\ge1$,
--   $$\Theta_k(1)\le R^kk^{k/2}(\sigma+2k^2+k)^{k/4}.$$
--
--   Here $\Theta_k(p)=\sup_{\|x\|_{\rm HS}\le1}\|\langle x,w^{\otimes k}\rangle\|_{L^p}$ with $w=Y+iZ$. These bounds are dimension-free and drive Corollaries 7.2–7.3.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 7, Proposition 7.1, eq. (7.1), p. 21

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem proposition_7_1 (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ) :
    (∀ μ : ℝ, 1 ≤ μ → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ μ →
      theta N k φ (μ / k) ≤
        ENNReal.ofReal (Rconst ^ k * (μ / k) ^ ((1 : ℝ) / 2) *
          (σ + 2 * μ ^ 2 + μ) ^ (((k : ℝ) - 1) / 2))) ∧
    ∀ k : ℕ, 1 ≤ k →
      theta N k φ 1 ≤
        ENNReal.ofReal (Rconst ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
          (σ + 2 * (k : ℝ) ^ 2 + k) ^ ((k : ℝ) / 4)) := by sorry
end VSPSqrt
