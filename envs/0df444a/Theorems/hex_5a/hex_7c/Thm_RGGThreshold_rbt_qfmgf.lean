-- Prove2me | Theorems.hex_5a.hex_7c.Thm_RGGThreshold_rbt_qfmgf
-- name    : RGGThreshold.rbt_qfmgf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:37.03313+00:00
-- url     : https://prove2.me/theorems/5a7c0d4c-8c2f-55e2-b116-d89ecb9c4430
-- title:
--   MGF of a quadratic form of bounded independent variables (Prop. 8.3, Schur-norm form)
-- statement:
--   There are absolute constants $C,c>0$ such that the following holds. Let $y=(y_1,\dots,y_m)$ have independent coordinates $y_i\sim\nu_i$ with $|y_i|\le b$ almost surely; write $m_i=\mathbb E y_i$, $e_i=\mathbb E y_i^2$, $\sigma_i^2=e_i-m_i^2$. Let $M$ be a real symmetric $m\times m$ matrix with zero diagonal, let $A_i=\sum_j M_{ij}m_j$, and let $R,A$ satisfy $\sum_j|M_{ij}|\le R$ and $|A_i|\le A$ for all $i$. Put
--
--   $$\delta_1=b^2R+bA,\qquad \delta_2=b^4\sum_{i,j}M_{ij}^2+b^2\sum_iA_i^2 .$$
--
--   If $\delta_1\le c$, then $\mathbb E[y^{\mathsf T}My]=\sum_{i,j}M_{ij}m_im_j$ and
--
--   $$\log\mathbb E\,e^{y^{\mathsf T}My}\;\le\;\sum_{i,j}M_{ij}m_im_j+2\sum_i\sigma_i^2A_i^2+\sum_{i,j}M_{ij}^2\sigma_i^2\sigma_j^2+C\,\delta_1\delta_2 .$$
--
--   The middle two terms are exactly $\tfrac12\operatorname{Var}(y^{\mathsf T}My)$, so this is the upper bound of Proposition 8.3 of the source, combined with the decentring step of Lemma 8.4, for bounded coordinates (variance proxy $b^2$). The operator norm of $M$ in the source's $\delta_1$ is replaced by the larger Schur bound $\max_i\sum_j|M_{ij}|$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Proposition 8.3, p.28, and its proof in Appendix A.4; Lemma 8.4 (decentring), p.28

import Mathlib

open MeasureTheory

namespace RGGThreshold

theorem rbt_qfmgf : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (m : ℕ) (ν : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (ν i)) → ∀ b : ℝ,
    (∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) →
    ∀ M : Fin m → Fin m → ℝ, (∀ i j, M i j = M j i) → (∀ i, M i i = 0) →
    ∀ R Aa : ℝ, (∀ i, ∑ j, |M i j| ≤ R) → (∀ i, |∑ j, M i j * ∫ y, y ∂(ν j)| ≤ Aa) →
    b ^ 2 * R + b * Aa ≤ c →
    ∫ y, (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) =
        ∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) ∧
    ∫ y, Real.exp (∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) ≤
      Real.exp (∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) +
        (2 * ∑ i, (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) * (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 +
          ∑ i, ∑ j, M i j ^ 2 * (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) *
            (∫ y, y ^ 2 ∂(ν j) - (∫ y, y ∂(ν j)) ^ 2)) +
        C * (b ^ 2 * R + b * Aa) *
          (b ^ 4 * ∑ i, ∑ j, M i j ^ 2 + b ^ 2 * ∑ i, (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2)) := by sorry

end RGGThreshold
