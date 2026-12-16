-- Prove2me | Theorems.hex_57.hex_0e.Thm_Chemotaxis_Paper1_Proposition_1_1_negative_branch
-- name    : Chemotaxis.Paper1.Proposition_1_1_negative_branch
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:03.623992+00:00
-- url     : https://prove2.me/theorems/570e4328-eb1e-5a2c-9011-6061dbbc866b
-- title:
--   Conditional global Cauchy existence and uniform upper bounds for nonpositive chemotactic sensitivity
-- statement:
--   Let $m$, $\alpha$, $\gamma$, and $\chi$ be real parameters with $m\ge 1$, $\alpha\ge 1$, and $\gamma\ge 1$. Here $m$ is the exponent in the chemotactic flux, $\alpha$ is the exponent in the logistic factor, $\gamma$ is the exponent in the chemical production term, and $\chi$ is the chemotactic sensitivity. The result is conditional on $\chi\le 0$. Let $u_0$ be any bounded, uniformly continuous, real-valued initial density on $\mathbb R$ with $u_0(x)\ge 0$ for every $x\in\mathbb R$. The spatial domain is the whole real line, with no prescribed spatial boundary conditions.
--
--   There exist real-valued functions $u(t,x)$ and $v(t,x)$, representing the population density and chemical field at time $t$ and position $x$, with the following properties.
--
--   1. For every $T>0$, the pair is a classical solution at every $0<t<T$ and every $x\in\mathbb R$. In particular, $u$ is differentiable in time and space and $v$ is differentiable in space there. Writing subscripts for partial derivatives, the equations are
--   $$
--   \begin{aligned}
--   u_t &= u_{xx}-\chi\,\partial_x(u^m v_x)+u(1-u^\alpha),\\
--   v_{xx}-v+u^\gamma &= 0.
--   \end{aligned}
--   $$
--   The density satisfies $u(t,x)\ge 0$ for every $t\ge 0$ and every $x\in\mathbb R$, and $u(0,x)=u_0(x)$ for every $x\in\mathbb R$. The initial trace is uniform in space. For every tolerance $\varepsilon>0$, there is a $\delta>0$ such that $|u(t,x)-u_0(x)|<\varepsilon$ for every $0\le t<\delta$ and every $x\in\mathbb R$.
--
--   2. For every real $M$ such that $u_0(x)\le M$ for all $x\in\mathbb R$, the density satisfies
--   $$
--   u(t,x)\le \max\{1,M\}\qquad\text{for every }t\ge 0\text{ and every }x\in\mathbb R.
--   $$
--
--   3. The long-time upper limit is at most $1$ uniformly in space. For every $\varepsilon>0$, there is a time $T_\varepsilon\ge 0$ such that $u(t,x)\le 1+\varepsilon$ for every $t\ge T_\varepsilon$ and every $x\in\mathbb R$.
--
--   The result gives global classical Cauchy existence for nonnegative data, including the identically zero datum, in the nonpositive sensitivity regime. It provides an upper bound valid at all nonnegative times from any upper bound on the datum, and a uniform eventual upper bound arbitrarily close to $1$, without asserting convergence to $1$.
--
--   See also Shen (arXiv 2605.04401v1), Proposition 1.1, PDF p. 6.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeBound.lean, lines 733-757, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.Proposition_1_1_negative_branch
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : ℝ → ℝ) (hu₀ : PaperNonnegativeInitialDatum u₀) :
    ∃ u v : ℝ → ℝ → ℝ,
      IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
      (∀ M, (∀ x, u₀ x ≤ M) →
        ∀ t x, 0 ≤ t → u t x ≤ max 1 M) ∧
      UniformLimsupLe u 1 := by sorry
