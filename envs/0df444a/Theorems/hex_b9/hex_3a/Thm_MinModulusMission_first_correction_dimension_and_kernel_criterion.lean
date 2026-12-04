-- Prove2me | Theorems.hex_b9.hex_3a.Thm_MinModulusMission_first_correction_dimension_and_kernel_criterion
-- name    : MinModulusMission.first_correction_dimension_and_kernel_criterion
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T17:01:26.455182+00:00
-- url     : https://prove2.me/theorems/b93ab8bd-0fa0-4cd1-af0f-2a991583b250
-- title:
--   A first correction controls dimension and every kernel coefficient
-- statement:
--   Let $U,V,W$ be vector spaces over a field $K$, with $V,W$ finite-dimensional. Let $A:U\to U$, $B:V\to U$, $C:U\to W$, and $D:V\to W$ be linear. Assume the explicit first-correction condition
--   $$ Dv=0\quad\hbox{and}\quad Dw=CBv\quad\Longrightarrow\quad v=0
--   \qquad(v,w\in V). $$
--   Then $\dim_K V\le\dim_K W$.
--
--   Moreover, every pair of coefficient sequences $u_m\in U$, $v_m\in V$ satisfying $u_0=0$ and
--   $$u_{m+1}+Au_m+Bv_m=0,\qquad Cu_m+Dv_m=0\qquad(m\ge0)$$
--   vanishes identically.
--
--   For the min-modulus research, these equations arise from a one-head weighted coin matrix with block form $\left(\begin{smallmatrix}tI+A&B\\C&D\end{smallmatrix}\right)$. The dimension bound compares its unmatched source and target spaces, while the sequence conclusion controls all orders of a potential kernel at infinity. The first-correction condition is an assumption: it is not proved for any suitable anchor of an arbitrary valid tuple. This theorem does not establish the central repeated-sum count or the mission conjecture.
-- source:
--   Conditional finite-correction argument.

import Mathlib

theorem MinModulusMission.first_correction_dimension_and_kernel_criterion (K U V W : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (A : U →ₗ[K] U) (B : V →ₗ[K] U) (C : U →ₗ[K] W) (D : V →ₗ[K] W)
    (h : ∀ v w, D v = 0 → D w = C (B v) → v = 0) :
    Module.finrank K V ≤ Module.finrank K W ∧
    ∀ (u : ℕ → U) (v : ℕ → V), u 0 = 0 →
      (∀ m, u (m+1) + A (u m) + B (v m) = 0) →
      (∀ m, C (u m) + D (v m) = 0) →
      (∀ m, u m = 0) ∧ (∀ m, v m = 0) := by sorry
