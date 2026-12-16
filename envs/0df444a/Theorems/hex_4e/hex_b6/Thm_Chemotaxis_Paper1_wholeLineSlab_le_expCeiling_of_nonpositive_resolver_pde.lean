-- Prove2me | Theorems.hex_4e.hex_b6.Thm_Chemotaxis_Paper1_wholeLineSlab_le_expCeiling_of_nonpositive_resolver_pde
-- name    : Chemotaxis.Paper1.wholeLineSlab_le_expCeiling_of_nonpositive_resolver_pde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:58.724118+00:00
-- url     : https://prove2.me/theorems/4eb65d5b-36b7-5a64-a50e-8b3b7941426d
-- title:
--   Conditional exponential upper bound for nonpositive chemotactic sensitivity on the real line
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic source, respectively, and let the chemotactic sensitivity $\chi$ satisfy $\chi\le 0$. Let $T>0$ be the time horizon, $C\ge 1$ the initial upper bound, and $A\in\mathbb R$ a uniform upper bound. Suppose the real-valued population $u(t,x)$ is jointly continuous for real time $t$ and position $x$. For every $t\in[0,T]$ and every $x\in\mathbb R$, assume $0\le u(t,x)\le A$. At time zero assume $u(0,x)\le C$ for every $x\in\mathbb R$. There are no spatial boundary conditions.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume the ordinary time derivative $u_t$ and the first and second spatial derivatives $u_x$ and $u_{xx}$ exist and satisfy
--   $$
--   u_t=u_{xx}-\chi\bigl(m u^{m-1}u_x v_x+u^m(v-u^\gamma)\bigr)+u(1-u^\alpha).
--   $$
--   Here $v(t,\cdot)$ is the bounded whole-line elliptic resolvent of $u(t,\cdot)^\gamma$, so $v-v_{xx}=u^\gamma$, and $v_x$ is its spatial derivative. The conditional conclusion is
--   $$
--   u(t,x)\le 1+(C-1)e^{-t}\qquad \text{for every }t\in[0,T]\text{ and every }x\in\mathbb R.
--   $$
--
--   The result replaces the assumed uniform upper bound by an explicit time-dependent upper bound determined by the initial ceiling $C$.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeBound.lean, lines 69-384, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_7c.Def_Chemotaxis_Paper1_WholeLineCauchyLongTimeBound
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineSlab_le_expCeiling_of_nonpositive_resolver_pde
    (p : CMParams) (hχ : p.χ ≤ 0)
    {T C A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : 1 ≤ C)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, 0 ≤ u t x)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, u 0 x ≤ C)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => u t y)
        (deriv (fun y : ℝ => u t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => u t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => u s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x -
          p.χ *
            (p.m * (u t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => u t y) x *
                deriv (frozenElliptic p (u t)) x +
              (u t x) ^ p.m *
                (frozenElliptic p (u t) x - (u t x) ^ p.γ)) +
          reactionFun p.α (u t x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      u t x ≤ wholeLineCauchyExpCeiling C t := by sorry
