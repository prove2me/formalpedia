-- Prove2me | Theorems.hex_9e.hex_51.Thm_FoundationsML_MultiClass_crammer_singer_soft_margin_primal_hinge_form
-- name    : FoundationsML.MultiClass.crammer_singer_soft_margin_primal_hinge_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:54.42869+00:00
-- url     : https://prove2.me/theorems/9e51d9f2-d98d-597f-93fe-8812fbf01598
-- title:
--   Crammer–Singer primal (7): slack constraints $\iff\xi_i\ge\ell_i(M)$, and (7) is minimization of $\tfrac12\beta\|M\|_2^2+\sum_i\ell_i(M)$
-- statement:
--   This theorem makes precise how the soft-margin primal problem of Crammer and Singer (JMLR 2001, Eq. (7)) relates to their multiclass hinge loss. The slack variables of Eq. (6) are exactly the hinge losses, and the problem is equivalent to an unconstrained regularized hinge-loss minimization.
--
--   **Setting.** Let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a sample with $x_i\in\mathbb R^n$ and $y_i\in\{1,\dots,k\}$, and let $\beta>0$. For a matrix $M\in\mathbb R^{k\times n}$ with rows $M_r$, write
--   $$
--   \ell_i(M)=\max_r\{M_r\cdot x_i+1-\delta_{y_i,r}\}-M_{y_i}\cdot x_i
--   $$
--   for the hinge loss of example $i$. A pair $(M,\xi)$ is feasible for (7) if
--   $$
--   M_{y_i}\cdot x_i+\delta_{y_i,r}-M_r\cdot x_i\ge1-\xi_i\qquad\text{for all }i,r .
--   $$
--   The objective of (7) is $\frac12\beta\|M\|_2^2+\sum_i\xi_i$, where $\|M\|_2^2=\sum_{r,j}M_{r,j}^2$. Let $J(M)=\frac12\beta\|M\|_2^2+\sum_i\ell_i(M)$.
--
--   **Statement.**
--
--   1. $(M,\xi)$ is feasible if and only if $\xi_i\ge\ell_i(M)$ for every $i$.
--   2. Feasibility forces $\xi_i\ge0$, as noted in the paper: for $r=y_i$ the constraint becomes $\xi_i\ge0$.
--   3. In problem (5), the constraints with $r=y_i$ hold automatically, since $M_{y_i}\cdot x_i+\delta_{y_i,y_i}-M_{y_i}\cdot x_i=1$.
--   4. $(M,\xi)$ is an optimal solution of (7) if and only if $M$ minimizes $J$ and $\xi_i=\ell_i(M)$ for every $i$. In that case the slacks are those of Eq. (6).
--
--   **Formalization Note.** Inner products are written $\sum_jM_{r,j}v_j$. The maximum over labels is `Finset.sup'`. Optimality means feasibility together with an objective value no larger than that of any feasible pair.
-- source:
--   Crammer, Singer, On the algorithmic implementation of multiclass kernel-based vector machines, JMLR 2:265-292, 2001 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 3, pp. 269-270: problem (5) (the r = y_i constraints are automatically satisfied), slack definition Eq. (6), soft-margin primal problem Eq. (7) (for r = y_i the constraints become xi_i >= 0)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_soft_margin_primal_hinge_form {n k m : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → Fin k) (β : ℝ) (hβ : 0 < β) :
    let score : (Fin k → Fin n → ℝ) → Fin k → (Fin n → ℝ) → ℝ := fun M r v => ∑ j, M r j * v j
    let loss : (Fin k → Fin n → ℝ) → Fin m → ℝ := fun M i =>
      (univ.sup' ⟨y i, mem_univ _⟩ fun r => score M r (x i) + 1 - (if y i = r then 1 else 0)) -
        score M (y i) (x i)
    let feasible : (Fin k → Fin n → ℝ) → (Fin m → ℝ) → Prop := fun M ξ =>
      ∀ i r, score M (y i) (x i) + (if y i = r then 1 else 0) - score M r (x i) ≥ 1 - ξ i
    let obj : (Fin k → Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun M ξ =>
      1 / 2 * β * (∑ r, ∑ j, M r j ^ 2) + ∑ i, ξ i
    let J : (Fin k → Fin n → ℝ) → ℝ := fun M => 1 / 2 * β * (∑ r, ∑ j, M r j ^ 2) + ∑ i, loss M i
    (∀ M ξ, feasible M ξ ↔ ∀ i, loss M i ≤ ξ i) ∧
    (∀ M ξ, feasible M ξ → ∀ i, 0 ≤ ξ i) ∧
    (∀ M i, score M (y i) (x i) + (if y i = y i then 1 else 0) - score M (y i) (x i) = 1) ∧
    (∀ M ξ, ((feasible M ξ ∧ ∀ M' ξ', feasible M' ξ' → obj M ξ ≤ obj M' ξ') ↔
      ((∀ M', J M ≤ J M') ∧ ∀ i, ξ i = loss M i))) := by sorry

end FoundationsML.MultiClass
