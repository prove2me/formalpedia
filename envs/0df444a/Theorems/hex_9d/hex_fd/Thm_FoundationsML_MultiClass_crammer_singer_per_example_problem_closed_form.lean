-- Prove2me | Theorems.hex_9d.hex_fd.Thm_FoundationsML_MultiClass_crammer_singer_per_example_problem_closed_form
-- name    : FoundationsML.MultiClass.crammer_singer_per_example_problem_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:54:25.97013+00:00
-- url     : https://prove2.me/theorems/9dfdada3-2698-4aa6-9fef-f96b251d4142
-- title:
--   Closed-form solution of the per-example multiclass-SVM subproblem (20) via Eq. (33) (Crammer–Singer)
-- statement:
--   This is the closed-form solution of the reduced optimization problem that Crammer and Singer's decomposition algorithm solves for one example at a time (*On the algorithmic implementation of multiclass kernel-based vector machines*, JMLR 2001). It combines Eq. (20), the change of variables (33)–(34), and Theorem 1.
--
--   **The per-example problem (20).** Let $k\ge1$ be the number of classes, $y$ the label of the chosen example, $A>0$ (the kernel value $K(x_p,x_p)$) and $B\in\mathbb R^k$. Write $\bar1_y$ for the indicator vector of $y$. The problem is
--   $$
--   \min_{\tau\in\mathbb R^k}\ \frac12A\,\tau\cdot\tau+B\cdot\tau\qquad\text{subject to}\quad\tau\le\bar1_y,\qquad\tau\cdot\bar1=0 .\qquad(20)
--   $$
--
--   **Statement.** Put $D=B/A+\bar1_y$, as in Eq. (33).
--
--   1. The equation $\sum_r\min\{\theta,D_r\}=\sum_rD_r-1$ has a unique solution $\theta^\star$.
--   2. For $\theta^\star$ as in item 1, define
--   $$
--   \tau^*_r=\min\{\theta^\star,D_r\}-\frac{B_r}A .
--   $$
--   Then $\tau^*$ is feasible for (20), and every feasible $\tau\ne\tau^*$ has a strictly larger objective value. So $\tau^*$ is the unique solution of (20).
--
--   Each step of the decomposition algorithm therefore reduces to the one-dimensional equation for $\theta^\star$, which the fixed-point iteration of Theorem 2 solves.
--
--   **Formalization Note.** Vectors are functions on $\{1,\dots,k\}$, and $\bar1_y$ is the indicator of the label $y$.
-- source:
--   Crammer, Singer, On the algorithmic implementation of multiclass kernel-based vector machines, JMLR 2:265-292, 2001 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 4, Eq. (20), and Section 6, Eqs. (33)-(34) and Theorem 1, pp. 274-277

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_per_example_problem_closed_form (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : 0 < A) (B : Fin k → ℝ) (y : Fin k) :
    let e : Fin k → ℝ := fun r => if r = y then 1 else 0
    let D : Fin k → ℝ := fun r => B r / A + e r
    (∃! θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1) ∧
    ∀ θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1 →
      let τs : Fin k → ℝ := fun r => min θ (D r) - B r / A
      (∀ r, τs r ≤ e r) ∧ ∑ r, τs r = 0 ∧
      ∀ τ : Fin k → ℝ, (∀ r, τ r ≤ e r) → ∑ r, τ r = 0 → τ ≠ τs →
        1 / 2 * A * ∑ r, τs r ^ 2 + ∑ r, B r * τs r < 1 / 2 * A * ∑ r, τ r ^ 2 + ∑ r, B r * τ r := by sorry

end FoundationsML.MultiClass
