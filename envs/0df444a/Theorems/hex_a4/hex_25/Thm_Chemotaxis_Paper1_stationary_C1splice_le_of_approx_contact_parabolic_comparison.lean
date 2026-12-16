-- Prove2me | Theorems.hex_a4.hex_25.Thm_Chemotaxis_Paper1_stationary_C1splice_le_of_approx_contact_parabolic_comparison
-- name    : Chemotaxis.Paper1.stationary_C1splice_le_of_approx_contact_parabolic_comparison
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:36.12039+00:00
-- url     : https://prove2.me/theorems/a42532b7-de48-5f5e-a9ef-ab60da9eca49
-- title:
--   Conditional parabolic comparison with a stationary profile joined to a constant
-- statement:
--   Let $T>0$ be the final time, $X\in\mathbb R$ the joining point, $B\in\mathbb R$ a bound, and $C,E\ge0$ constants controlling growth and error. Let $A\colon\mathbb R\to\mathbb R$ be a stationary profile and $u\colon\mathbb R^2\to\mathbb R$ a time-dependent profile. Assume that $A(x)=A(X)$ for every $x\le X$, that $A'(X)=0$, and that $A$ is twice continuously differentiable at every $x\ne X$. Set $w(t,x)=A(x)-u(t,x)$. Assume that $w$ is jointly continuous on $\mathbb R^2$, that $|w(t,x)|\le B$ for all $t\in[0,T]$ and $x\in\mathbb R$, and that $w(0,x)\le0$ for every $x\in\mathbb R$. For each $t\in(0,T]$, assume that $u(t,\cdot)$ is twice continuously differentiable on $\mathbb R$ and that the time derivative $w_t(t,x)$ exists at every $x\in\mathbb R$.
--
--   For every error tolerance $\eta>0$, every $t\in(0,T]$, and every $x\ne X$, assume that $w(t,x)>0$, $|w_x(t,x)|<\eta$, and $w_{xx}(t,x)<\eta$ together imply $w_t(t,x)\le Cw(t,x)+E\eta$. At the joining point, for every $\eta>0$ and $t\in(0,T]$, assume that $w(t,X)>0$, $u_x(t,X)=0$, and $-u_{xx}(t,X)<\eta$ together imply $w_t(t,X)\le Cw(t,X)+E\eta$. Subscripts denote partial derivatives with respect to time $t$ or space $x$. Under these conditions, the comparison holds on the whole line.
--
--   $$
--   A(x)\le u(t,x)\qquad\text{for every }t\in[0,T]\text{ and every }x\in\mathbb R.
--   $$
--
--   The result propagates the initial ordering using separate contact inequalities away from and at the joining point. No second derivative of $A$ at $X$ or spatial boundary condition at a finite endpoint is required.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityC1SpliceApproxComparisonNatural.lean, lines 22-213, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set

theorem Chemotaxis.Paper1.stationary_C1splice_le_of_approx_contact_parabolic_comparison
    {T B C E X : ℝ} {A : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hAleft : ∀ x, x ≤ X → A x = A X)
    (hAX : HasDerivAt A 0 X)
    (hAaway : ∀ x, x ≠ X → ContDiffAt ℝ 2 A x)
    (hcont : Continuous (fun q : ℝ × ℝ => A q.2 - u q.1 q.2))
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |A x - u t x| ≤ B)
    (hinit : ∀ x, A x ≤ u 0 x)
    (huspace : ∀ ⦃t⦄, t ∈ Set.Ioc (0 : ℝ) T → ContDiff ℝ 2 (u t))
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => A x - u s x)
        (deriv (fun s : ℝ => A x - u s x) t) t)
    (hpdeAway : ∀ ⦃eta : ℝ⦄, 0 < eta → ∀ ⦃t x : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T → x ≠ X →
      0 < A x - u t x →
      |deriv (fun y : ℝ => A y - u t y) x| < eta →
      deriv (deriv (fun y : ℝ => A y - u t y)) x < eta →
      deriv (fun s : ℝ => A x - u s x) t ≤
        C * (A x - u t x) + E * eta)
    (hpdeSplice : ∀ ⦃eta : ℝ⦄, 0 < eta → ∀ ⦃t : ℝ⦄,
      t ∈ Set.Ioc (0 : ℝ) T →
      0 < A X - u t X →
      deriv (u t) X = 0 →
      -deriv (deriv (u t)) X < eta →
      deriv (fun s : ℝ => A X - u s X) t ≤
        C * (A X - u t X) + E * eta) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, A x ≤ u t x := by sorry
