-- Prove2me | Theorems.hex_b3.hex_ab.Thm_GaussProcSparsify_Optimal_Euler_lse_second_order
-- name    : GaussProcSparsify.Optimal.Euler.lse_second_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:44.73972+00:00
-- url     : https://prove2.me/theorems/b3ab9325-3e30-5d97-8fa0-f3e07e1be14a
-- title:
--   First- and second-order bounds for log-sum-exp increments
-- statement:
--   Let $I$ be a finite nonempty index set, $\beta>0$, and $x,y\in\mathbb R^I$. Write $\omega_i=e^{\beta x_i}/\sum_{r}e^{\beta x_r}$ for the softmax weights at $x$ and $\operatorname{lse}_\beta(x)=\frac1\beta\log\sum_i e^{\beta x_i}$. Then
--   $$\sum_{i\in I}\omega_i y_i\;\le\;\operatorname{lse}_\beta(x+y)-\operatorname{lse}_\beta(x)\;\le\;\sum_{i\in I}\omega_i y_i+\frac\beta2\sum_{i\in I}y_i^2 .$$
--
--   The left inequality is convexity of $\operatorname{lse}_\beta$ (its gradient at $x$ is $\omega$); the right one is a second-order Taylor bound (the Hessian of $\operatorname{lse}_\beta$ is $\beta$ times a covariance matrix of a law supported on the coordinates). It replaces the pointwise differentiation of the softmax path (equation (15), PDF p. 15) by a one-step increment bound in a time discretization of the shift ODE (14).
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF p. 15, eq. (15) (derivative of the softmax path), discretized

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.lse_second_order {ι : Type} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (x y : ι → ℝ) :
    (∑ i, Real.exp (β * x i) / (∑ r, Real.exp (β * x r)) * y i) ≤
        lse β (fun i => x i + y i) - lse β x ∧
      lse β (fun i => x i + y i) - lse β x ≤
        (∑ i, Real.exp (β * x i) / (∑ r, Real.exp (β * x r)) * y i) + β / 2 * ∑ i, y i ^ 2 := by sorry
