-- Prove2me | Theorems.hex_69.hex_8b.Thm_Chemotaxis_Paper1_leftHalfLine_nonpos_of_linear_abs_pde
-- name    : Chemotaxis.Paper1.leftHalfLine_nonpos_of_linear_abs_pde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:35.544146+00:00
-- url     : https://prove2.me/theorems/698b798f-ce72-5332-8386-d63763d595a3
-- title:
--   Nonpositivity principle for a parabolic inequality on a left half-line
-- statement:
--   Let $T>0$ be the final time and $x_0\in\mathbb R$ the spatial endpoint. Let $A,K,L\ge 0$ be real constants, with $A$ an upper bound and $K$ and $L$ the coefficients of the absolute-value gradient and zeroth-order terms, respectively. Let $d\colon\mathbb R^2\to\mathbb R$ be jointly continuous. For every $t\in[0,T]$ and every $x\le x_0$, assume $d(t,x)\le A$. Assume $d(0,x)\le 0$ for every $x\le x_0$ and $d(t,x_0)\le 0$ for every $t\in[0,T]$.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume that the time derivative $d_t$ and the first and second spatial derivatives $d_x$ and $d_{xx}$ exist at $(t,x)$. For every $t\in(0,T]$ and every $x<x_0$, assume
--   $$
--   d_t(t,x)\le d_{xx}(t,x)+K|d_x(t,x)|+L|d(t,x)|.
--   $$
--   Then
--   $$
--   d(t,x)\le 0\qquad\text{for every }t\in[0,T]\text{ and every }x\le x_0.
--   $$
--
--   This maximum principle propagates nonpositivity from the initial line and the finite spatial endpoint under a one-sided upper bound on the unbounded strip.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineWeightedComparison.lean, lines 20-157, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set Real

theorem Chemotaxis.Paper1.leftHalfLine_nonpos_of_linear_abs_pde
    {T x₀ A K L : ℝ} {d : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcont : Continuous (fun z : ℝ × ℝ => d z.1 z.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, d t x ≤ A)
    (hinit : ∀ x ∈ Set.Iic x₀, d 0 x ≤ 0)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, d t x₀ ≤ 0)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => d s x)
        (deriv (fun s : ℝ => d s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => d t y)
        (deriv (fun y : ℝ => d t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => d s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x +
          K * |deriv (fun y : ℝ => d t y) x| + L * |d t x|) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, d t x ≤ 0 := by sorry
