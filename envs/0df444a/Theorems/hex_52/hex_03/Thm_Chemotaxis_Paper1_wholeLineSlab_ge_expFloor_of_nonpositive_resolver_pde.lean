-- Prove2me | Theorems.hex_52.hex_03.Thm_Chemotaxis_Paper1_wholeLineSlab_ge_expFloor_of_nonpositive_resolver_pde
-- name    : Chemotaxis.Paper1.wholeLineSlab_ge_expFloor_of_nonpositive_resolver_pde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:13.147675+00:00
-- url     : https://prove2.me/theorems/5203d2db-ed6d-5422-9e1e-ab61b85aa179
-- title:
--   Conditional exponential lower bound for nonpositive chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic forcing, respectively, and let the chemotactic sensitivity satisfy $\chi\le 0$. Let $T>0$ be the terminal time and $A\in\mathbb R$ a given upper bound on the slab. This conditional estimate uses a real initial lower bound $C$ and a real exponential rate $\lambda$ with $0<\lambda\le C\le 1$.
--
--   Let the density $u(t,x)$ be jointly continuous on $\mathbb R^2$, with time $t$ and whole-line spatial coordinate $x$. Assume $0\le u(t,x)\le A$ for every $t\in[0,T]$ and every $x\in\mathbb R$, and $C\le u(0,x)$ for every $x\in\mathbb R$. For every $t\in(0,T]$ and $x\in\mathbb R$, assume that the ordinary partial derivatives $u_t$, $u_x$, and $u_{xx}$ exist and satisfy
--   $$
--   u_t=u_{xx}-\chi\bigl(m u^{m-1}u_xv_x+u^m(v-u^\gamma)\bigr)+u(1-u^\alpha).
--   $$
--   Here $v(t,\cdot)$ is the bounded whole-line elliptic response satisfying $-v_{xx}+v=u(t,\cdot)^\gamma$, and subscripts denote differentiation in the indicated variable. Then
--   $$
--   \forall t\in[0,T]\ \forall x\in\mathbb R,\quad 1+(C-1)e^{-\lambda t}\le u(t,x).
--   $$
--
--   This estimate gives a spatially uniform lower comparison function that starts at $C$ and has an exponentially decreasing deficit from $1$. It does not assert convergence of the density.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeFloor.lean, lines 116-449, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_75.hex_33.Def_Chemotaxis_Paper1_UniformTwoSidedConvergence
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineSlab_ge_expFloor_of_nonpositive_resolver_pde
    (p : CMParams) (hχ : p.χ ≤ 0)
    {T C lam A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hC1 : C ≤ 1) (hα : 1 ≤ p.α)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, 0 ≤ u t x)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, C ≤ u 0 x)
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
      wholeLineCauchyExpFloor C lam t ≤ u t x := by sorry
