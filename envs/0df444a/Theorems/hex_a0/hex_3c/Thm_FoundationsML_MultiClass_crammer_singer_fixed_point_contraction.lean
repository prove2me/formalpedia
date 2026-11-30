-- Prove2me | Theorems.hex_a0.hex_3c.Thm_FoundationsML_MultiClass_crammer_singer_fixed_point_contraction
-- name    : FoundationsML.MultiClass.crammer_singer_fixed_point_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:59.257122+00:00
-- url     : https://prove2.me/theorems/a03c8559-a36d-5317-952f-09f241c9c6e2
-- title:
--   Fixed-point algorithm for the reduced multiclass-SVM QP converges at rate $1-1/k$ (Crammer–Singer, Thm 2)
-- statement:
--   This is Theorem 2 of Crammer and Singer, *On the algorithmic implementation of multiclass kernel-based vector machines* (JMLR 2001, Section 6, pp. 278–279). It concerns the fixed-point algorithm that computes the threshold $\theta^\star$ of their closed-form solution of the reduced multiclass-SVM quadratic program (Theorem 1).
--
--   **Setting.** Let $k\ge1$ and $D\in\mathbb R^k$. Let $\theta^\star$ satisfy
--   $$
--   \sum_{r=1}^k\min\{\theta^\star,D_r\}=\sum_{r=1}^kD_r-1 ,
--   $$
--   and define
--   $$
--   F(\theta)=\frac1k\sum_{r=1}^k\max\{\theta,D_r\}-\frac1k .\qquad(39)
--   $$
--   The algorithm iterates $\theta_{l+1}=F(\theta_l)$ from a starting value with $\theta_1\le\max_rD_r$.
--
--   **Statement.**
--
--   1. $\theta^\star$ is a fixed point of $F$: $\theta^\star=F(\theta^\star)$ (Eqs. (38), (40)).
--   2. For every $l\ge1$,
--   $$
--   |\theta_{l+1}-\theta^\star|\le\Big(1-\frac1k\Big)|\theta_l-\theta^\star| .
--   $$
--
--   Consequently $\theta_l\to\theta^\star$ geometrically, with ratio $1-1/k$ depending only on the number of classes.
--
--   **Formalization Note.** The paper states the bound as a ratio $|\theta_{l+1}-\theta^\star|/|\theta_l-\theta^\star|\le1-1/k$. It is stated here in multiplied-out form, which also covers $\theta_l=\theta^\star$. The hypothesis $\theta_1\le\max_rD_r$ is written as $\theta_1\le D_r$ for some $r$.
-- source:
--   Crammer, Singer, On the algorithmic implementation of multiclass kernel-based vector machines, JMLR 2:265-292, 2001 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 6, Eqs. (38)-(40) and Theorem 2, pp. 278-279

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_fixed_point_contraction (k : ℕ) (hk : 1 ≤ k) (D : Fin k → ℝ) (θs : ℝ)
    (hθs : ∑ r, min θs (D r) = ∑ r, D r - 1)
    (θ : ℕ → ℝ) (hθ1 : ∃ r, θ 1 ≤ D r)
    (hrec : ∀ l, θ (l + 1) = (1 / k) * ∑ r, max (θ l) (D r) - 1 / k) :
    θs = (1 / k) * ∑ r, max θs (D r) - 1 / k ∧
    ∀ l, 1 ≤ l → |θ (l + 1) - θs| ≤ (1 - 1 / k) * |θ l - θs| := by sorry

end FoundationsML.MultiClass
