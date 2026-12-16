-- Prove2me | Theorems.hex_6c.hex_4e.Thm_Chemotaxis_HigherDim_exists_vanishing_data
-- name    : Chemotaxis.HigherDim.exists_vanishing_data
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:34.177112+00:00
-- url     : https://prove2.me/theorems/6c4e2e39-c0ae-5c56-95d6-383e88d65269
-- title:
--   Elliptically coupled profiles with a locally vanishing density
-- statement:
--   Let $n$ be a positive integer, let $\Omega\subset\mathbb R^n$ be open, and fix $x_0\in\Omega$. Let $\mu,\nu,\gamma>0$ be the signal decay rate, signal production rate, and production exponent, respectively, and let $0<m<1$ be the density exponent in the chemotactic flux. There exist a signal profile $V$ and a density profile $g$ in $C^2(\mathbb R^n)$, a radius $r>0$, constants $c>0$ and $A\ge0$, a compact set $K$, and exterior values $v_1\in\mathbb R$ and $g_1>0$ with the following properties.
--
--   1. The closed Euclidean ball $\overline B_r(x_0)$ is contained in $K$, and $K\subseteq\Omega$.
--   2. On $\mathbb R^n$, one has $g\ge0$ and $V\ge1$. For every $x\notin K$, one has $V(x)=v_1$ and $g(x)=g_1$.
--   3. For every $x\in\mathbb R^n$, the gradient satisfies $\|\nabla g(x)\|\le A g(x)^{1-m}$. For every $x\in\overline B_r(x_0)$, one has $g(x)=0$.
--   4. The profiles satisfy the elliptic equation
--   $$
--   \mu V(x)-\Delta V(x)=\nu g(x)^\gamma\qquad\text{for every }x\in\mathbb R^n,
--   $$
--   where $\Delta$ is the spatial Laplacian.
--   5. The signal satisfies $V(x_0)=1$ and $\nabla V(x_0)=0$. Its radial derivative obeys
--   $$
--   \langle\nabla V(x),x-x_0\rangle\ge c\|x-x_0\|^2\qquad\text{for every }x\in\overline B_r(x_0),
--   $$
--   where $\langle\cdot,\cdot\rangle$ and $\|\cdot\|$ are the Euclidean inner product and norm.
--
--   This construction supplies a density that vanishes on an interior ball together with an elliptically coupled signal whose outward radial component has a quadratic lower bound there. No boundary condition on $\Omega$ is imposed.
-- source:
--   Chemotaxis/HigherDim/InitialData.lean, lines 402-648, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter MeasureTheory
open Laplacian
open scoped Topology BigOperators

theorem Chemotaxis.HigherDim.exists_vanishing_data {n : ℕ} (hn : 0 < n) {μ ν γ m : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hγ : 0 < γ)
    (hm : 0 < m) (hm1 : m < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ (V g : EuclideanSpace ℝ (Fin n) → ℝ) (r c A : ℝ)
      (K : Set (EuclideanSpace ℝ (Fin n))) (v₁ g₁ : ℝ),
      0 < r ∧ 0 < c ∧ 0 ≤ A ∧ 0 < g₁ ∧ IsCompact K ∧ K ⊆ Ω ∧
      Metric.closedBall x₀ r ⊆ K ∧
      ContDiff ℝ 2 V ∧ ContDiff ℝ 2 g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, 1 ≤ V x) ∧
      (∀ x, x ∉ K → V x = v₁ ∧ g x = g₁) ∧
      (∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - m)) ∧
      (∀ x ∈ Metric.closedBall x₀ r, g x = 0) ∧
      (∀ x, μ * V x - Δ V x = ν * g x ^ γ) ∧
      V x₀ = 1 ∧ fderiv ℝ V x₀ = 0 ∧
      ∀ x ∈ Metric.closedBall x₀ r,
        c * ‖x - x₀‖ ^ 2 ≤ inner ℝ (gradient V x) (x - x₀) := by sorry
