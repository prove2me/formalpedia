-- Prove2me | Theorems.hex_71.hex_b3.Thm_Chemotaxis_Paper1_exists_wholeLineSlab_approx_max_deriv_data_C1splice
-- name    : Chemotaxis.Paper1.exists_wholeLineSlab_approx_max_deriv_data_C1splice
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:51:04.292599+00:00
-- url     : https://prove2.me/theorems/71b3c149-9e59-5cc9-8642-8422e62c2aa2
-- title:
--   Conditional approximate maximum on a whole-line slab with a differentiable join
-- statement:
--   Let $T>0$ be the final time, let $\delta>0$ and $\rho>0$ be the value and derivative tolerances, and let $X\in\mathbb R$ be the join location. Let $A$ be a real spatial profile on $\mathbb R$, let $u$ be a real field on $\mathbb R^2$, and let $\lambda$ be a real function of time on $\mathbb R$ with $\lambda(t)>0$ for every $t\in[0,T]$. Set $f(t,x)=\lambda(t)(A(x)-u(t,x))$. Assume that $f$ is jointly continuous on $\mathbb R^2$, that $f(t,x)\le B$ for every $t\in[0,T]$ and $x\in\mathbb R$, and that $f(0,x)\le C$ for every $x\in\mathbb R$, where $B,C$ are real upper bounds. Write $S=\sup_{0\le s\le T,\,y\in\mathbb R}f(s,y)$ for the slab supremum and require $C+2\delta<S$.
--
--   Assume $A(x)=A(X)$ for all $x\le X$, that $A$ is differentiable at $X$ with $A'(X)=0$, and that it is twice continuously differentiable at every $x\ne X$. For each $t\in(0,T]$ require $u(t,\cdot)$ to be twice continuously differentiable on $\mathbb R$, and for each such $t$ and every $x\in\mathbb R$ require $f(\cdot,x)$ to be differentiable at $t$. Subscripts denote partial derivatives.
--
--   Conditional on these assumptions, there exist a time $t\in(0,T]$ and a point $x\in\mathbb R$ at which all of the following hold.
--
--   1. The value is within the specified tolerance of the slab supremum.
--
--   $$
--   S-2\delta<f(t,x).
--   $$
--
--   2. The time derivative is nonnegative.
--
--   $$
--   f_t(t,x)\ge0.
--   $$
--
--   3. The spatial derivative data depend on whether the point lies at the join.
--
--   $$
--   \begin{cases}
--   |f_x(t,x)|<\rho\ \text{and}\ f_{xx}(t,x)<\rho & \text{if }x\ne X,\\
--   u_x(t,X)=0\ \text{and}\ -\lambda(t)u_{xx}(t,X)<\rho & \text{if }x=X.
--   \end{cases}
--   $$
--
--   The result provides a positive-time near-maximizing point for a weighted profile comparison on the entire line. At the join it gives conditions on the smooth field rather than requiring a second spatial derivative of the comparison profile there.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityC1SpliceParabolicComparisonNatural.lean, lines 201-448, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_c6.Def_Chemotaxis_Paper1_WholeLineCauchySpaceTimeMaximum
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.exists_wholeLineSlab_approx_max_deriv_data_C1splice
    {T C B delta rho X : ℝ} {A : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {scale : ℝ → ℝ}
    (hT : 0 < T) (hdelta : 0 < delta) (hrho : 0 < rho)
    (hscale : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < scale t)
    (hcont : Continuous
      (fun q : ℝ × ℝ => scale q.1 * (A q.2 - u q.1 q.2)))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      scale t * (A x - u t x) ≤ B)
    (hinit : ∀ x, scale 0 * (A x - u 0 x) ≤ C)
    (hgap : C + 2 * delta <
      wholeLineSlabSup T (fun t x => scale t * (A x - u t x)))
    (hAleft : ∀ x, x ≤ X → A x = A X)
    (hAX : HasDerivAt A 0 X)
    (hAaway : ∀ x, x ≠ X → ContDiffAt ℝ 2 A x)
    (huspace : ∀ ⦃t⦄, t ∈ Set.Ioc (0 : ℝ) T → ContDiff ℝ 2 (u t))
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => scale s * (A x - u s x))
        (deriv (fun s : ℝ => scale s * (A x - u s x)) t) t) :
    ∃ t ∈ Set.Ioc (0 : ℝ) T, ∃ x : ℝ,
      wholeLineSlabSup T (fun s y => scale s * (A y - u s y)) - 2 * delta <
        scale t * (A x - u t x) ∧
      0 ≤ deriv (fun s : ℝ => scale s * (A x - u s x)) t ∧
      ((x ≠ X ∧
          |deriv (fun y : ℝ => scale t * (A y - u t y)) x| < rho ∧
          deriv (deriv (fun y : ℝ => scale t * (A y - u t y))) x < rho) ∨
        (x = X ∧ deriv (u t) X = 0 ∧
          -scale t * deriv (deriv (u t)) X < rho)) := by sorry
