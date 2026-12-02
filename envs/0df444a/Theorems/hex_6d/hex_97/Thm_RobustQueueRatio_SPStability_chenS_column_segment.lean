-- Prove2me | Theorems.hex_6d.hex_97.Thm_RobustQueueRatio_SPStability_chenS_column_segment
-- name    : RobustQueueRatio.SPStability.chenS_column_segment
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:02:16.046403+00:00
-- url     : https://prove2.me/theorems/6d97741a-e21d-53a9-856f-ee49ac588ef2
-- title:
--   Chen-$S$ along a segment of matrices differing in one column
-- statement:
--   This is the matrix form of the Chen-$S$ half of Theorem 5(ii) (orthogonal convexity of Chen-$S$).
--
--   Let $B_1,B_2$ be real $J\times J$ matrices that differ only in column $k$, let $p\in\mathbb R^J$, and set $B(t)=tB_1+(1-t)B_2$ for $t\in[0,1]$. Assume that every $B(t)$, $t\in[0,1]$, is invertible with $B(t)^{-1}$ completely-$S$ (Definition 4 of the source). If the pairs
--   $$
--   \bigl(B_1^{-1},\,B_1^{-1}p\bigr)\quad\text{and}\quad\bigl(B_2^{-1},\,B_2^{-1}p\bigr)
--   $$
--   are Chen-$S$ (Definition 5 of the source), then for every $\lambda\in[0,1]$ the pair
--   $$
--   \bigl(B(\lambda)^{-1},\,B(\lambda)^{-1}p\bigr)
--   $$
--   is Chen-$S$.
--
--   In the network setting, $B_i=CMQ\Delta_i$ for ratio-matrix neighbors $\Delta_1,\Delta_2$ that differ in column $k$ (a station), and $p=\rho-e$. Then $B(\lambda)=CMQ(\lambda\Delta_1+(1-\lambda)\Delta_2)$, $B(\lambda)^{-1}=R_{\Delta}$ and $B(\lambda)^{-1}p=\theta_{\Delta}$. So this statement is exactly the Chen-$S$ part of Theorem 5(ii) once completely-$S$ along the segment is known from Theorem 5(i) and Lemma 3.
--
--   **Formalization Note** Lean's `M⁻¹` is the matrix inverse, and `IsChenS R θ` and `IsCompletelyS R` are the platform definitions of Definitions 4–5.
-- source:
--   Zhao, Gurvich & Hasenbein, arXiv:2303.17746v3: Definitions 4-5 (p. 10), Theorem 5(ii) (p. 13), Theorem 6 and Lemma 3 (p. 14), proof of Theorem 5 (pp. 27-29). Matrix form of the Chen-S part of Theorem 5(ii).

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
open Matrix

namespace RobustQueueRatio.SPStability

/-- Chen-S is preserved along a segment of matrices `B(t) = t B₁ + (1 - t) B₂` whose inverses
are the reflection matrices, when `B₁` and `B₂` differ only in column `k`. -/
theorem chenS_column_segment {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (p : Fin J → ℝ)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (hc₁ : IsChenS B₁⁻¹ (B₁⁻¹ *ᵥ p)) (hc₂ : IsChenS B₂⁻¹ (B₂⁻¹ *ᵥ p))
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    IsChenS (lam • B₁ + (1 - lam) • B₂)⁻¹ ((lam • B₁ + (1 - lam) • B₂)⁻¹ *ᵥ p) := by sorry

end RobustQueueRatio.SPStability
