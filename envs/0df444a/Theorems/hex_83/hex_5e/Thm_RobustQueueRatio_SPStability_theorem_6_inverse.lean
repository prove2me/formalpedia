-- Prove2me | Theorems.hex_83.hex_5e.Thm_RobustQueueRatio_SPStability_theorem_6_inverse
-- name    : RobustQueueRatio.SPStability.theorem_6_inverse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:06:24.72758+00:00
-- url     : https://prove2.me/theorems/835e412a-fa36-5cc3-8165-7bcc9b29617f
-- title:
--   Theorem 6: the reflection matrix is affine along a neighbour segment
-- statement:
--   Let $B_1,B_2$ be invertible real $J\times J$ matrices that agree outside column $k$. For $t\in\mathbb R$ put $B(t)=tB_1+(1-t)B_2$ and assume $B(t)$ is invertible. Then $B(t)^{-1}$ is an affine combination of $B_1^{-1}$ and $B_2^{-1}$:
--
--   $$
--   B(t)^{-1}=\beta\,B_1^{-1}+(1-\beta)\,B_2^{-1},\qquad \beta=\frac{t\det B_1}{\det B(t)} .
--   $$
--
--   This is the first form of Theorem 6 of the source, written for the reflection matrices $R_{\Delta_i}=B_i^{-1}$ of ratio-matrix neighbours. By the determinant identity $\det B(t)=t\det B_1+(1-t)\det B_2$ we have
--
--   $$
--   \beta=\frac{t\det R_{\Delta_2}}{t\det R_{\Delta_2}+(1-t)\det R_{\Delta_1}} .
--   $$
--
--   When $\det B_1$ and $\det B_2$ have the same sign and $t\in[0,1]$, this lies in $[0,1]$. Thus along a neighbour segment the reflection matrix runs over the segment $[R_{\Delta_2},R_{\Delta_1}]$, reparametrised monotonically.
--
--   **Formalization Note** The statement assumes only that the three determinants are nonzero; $t$ is arbitrary.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3, Theorem 6 (p. 14) and its proof via Lemma 4 (pp. 26-27).

import Mathlib
open Matrix

namespace RobustQueueRatio.SPStability

theorem theorem_6_inverse {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ)
    (h₁ : B₁.det ≠ 0) (h₂ : B₂.det ≠ 0) (ht : (t • B₁ + (1 - t) • B₂).det ≠ 0) :
    (t • B₁ + (1 - t) • B₂)⁻¹ =
      (t * B₁.det / (t • B₁ + (1 - t) • B₂).det) • B₁⁻¹ +
        (1 - t * B₁.det / (t • B₁ + (1 - t) • B₂).det) • B₂⁻¹ := by sorry

end RobustQueueRatio.SPStability
