-- Prove2me | Theorems.hex_98.hex_91.Thm_FoundationsML_MultiClass_output_code_reduced_qp_threshold_solution
-- name    : FoundationsML.MultiClass.output_code_reduced_qp_threshold_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:27:55.467156+00:00
-- url     : https://prove2.me/theorems/9891739c-913d-5226-9199-794e1b5e3b57
-- title:
--   Minimum-norm point of $\{\nu\le D,\ \nu\cdot\mathbf 1=D\cdot\mathbf 1-1\}$ is $\min(\theta_0,D)$ (Crammer–Singer, Lemma 3, Corollary 4, Theorem 5)
-- statement:
--   This is the analytic solution of the reduced quadratic program that forms the inner loop of the Crammer–Singer algorithm for learning continuous output codes (Section 6.1).
--
--   Let $k\ge1$ and $D\in\mathbb R^k$. The reduced problem (Eq. (33)) is
--
--   $$
--   \min_{\nu\in\mathbb R^k}\ \|\nu\|^2\quad\text{subject to}\quad \nu\le D\ \text{(componentwise)},\qquad \nu\cdot\mathbf 1=D\cdot\mathbf 1-1 .
--   $$
--
--   For a threshold $\theta\in\mathbb R$ let $\nu^\theta_r=\min(\theta,D_r)$ (Eq. (34)) and $F(\theta)=\nu^\theta\cdot\mathbf 1=\sum_{r=1}^k\min(\theta,D_r)$. Then:
--
--   1. **(Lemma 3)** $F$ is piecewise linear, with slope equal to the number of bounds above the threshold: for every $\theta$,
--   $$
--   F(\theta)=\sum_{r:\,D_r<\theta}D_r+\theta\cdot\#\{r:\theta\le D_r\}.
--   $$
--   2. **(Corollary 4)** There is a unique $\theta_0\le\max_r D_r$ with $F(\theta_0)=D\cdot\mathbf 1-1$.
--   3. **(Theorem 5)** If $F(\theta_0)=D\cdot\mathbf 1-1$, then $\nu^{\theta_0}$ is feasible and is the unique optimum: every feasible $\nu\neq\nu^{\theta_0}$ satisfies $\|\nu^{\theta_0}\|^2<\|\nu\|^2$.
--
--   The reduced problem arises from the per-example dual step $\max_\tau -\tfrac12A\,\tau\cdot\tau-B\cdot\tau$ subject to $\tau\le\mathbf 1_y$, $\tau\cdot\mathbf 1=0$ via $\nu=\tau+B/A$, $D=B/A+\mathbf 1_y$. The theorem shows that this step is solved exactly by a one-dimensional search for the threshold $\theta_0$, which can be found in $O(k\log k)$ time by sorting $D$.
--
--   **Formalization Note** Item 1 is stated without sorting $D$, which is equivalent to the paper's Eq. (35) on each interval $(D_{r+1},D_r)$. The condition $\theta_0\le D_1$ is written as $\exists r,\ \theta_0\le D_r$.
-- source:
--   Crammer and Singer, On the Learnability and Design of Output Codes for Multiclass Problems, COLT 2000, https://www.learningtheory.org/colt2000/papers/CrammerSinger.pdf, Section 6.1 (An analytic solution), pp. 42-43: reduced problem Eq. (33), threshold vector Eq. (34), F(theta), Lemma 3 with Eq. (35), Corollary 4 and Theorem 5

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem output_code_reduced_qp_threshold_solution {k : ℕ} (hk : 0 < k) (D : Fin k → ℝ) :
    let F : ℝ → ℝ := fun θ => ∑ r, min θ (D r)
    -- Lemma 3: `F` is piecewise linear, slope = number of bounds `D r ≥ θ`
    (∀ θ, F θ = ∑ r ∈ univ.filter (fun r => D r < θ), D r +
        θ * ((univ.filter fun r => θ ≤ D r).card : ℝ)) ∧
    -- Corollary 4: a unique `θ₀ ≤ max_r D r` solves `F θ₀ = ∑ D - 1`
    (∃! θ₀ : ℝ, (∃ r, θ₀ ≤ D r) ∧ F θ₀ = ∑ r, D r - 1) ∧
    -- Theorem 5: for that `θ₀`, `ν^{θ₀} = min θ₀ D` is the unique minimum-norm feasible point
    (∀ θ₀ : ℝ, F θ₀ = ∑ r, D r - 1 →
      (∀ r, min θ₀ (D r) ≤ D r) ∧ ∑ r, min θ₀ (D r) = ∑ r, D r - 1 ∧
      ∀ ν : Fin k → ℝ, (∀ r, ν r ≤ D r) → ∑ r, ν r = ∑ r, D r - 1 →
        ν ≠ (fun r => min θ₀ (D r)) → ∑ r, min θ₀ (D r) ^ 2 < ∑ r, ν r ^ 2) := by sorry

end FoundationsML.MultiClass
