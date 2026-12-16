-- Prove2me | Theorems.hex_ab.hex_86.Thm_Chemotaxis_Paper1_wholeLineSlab_le_chiPosEquilibriumDescent_of_positive_resolver_pde
-- name    : Chemotaxis.Paper1.wholeLineSlab_le_chiPosEquilibriumDescent_of_positive_resolver_pde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:09.136204+00:00
-- url     : https://prove2.me/theorems/ab86257c-bea9-56c8-977a-8b8cdd7aedc0
-- title:
--   Conditional exponential upper bound for supercritical chemotaxis on the real line
-- statement:
--   Let $m,\gamma,\alpha\ge 1$ be real exponents for the density-dependent chemotactic flux, chemoattractant production, and logistic reaction, respectively. Let $\chi>0$ be the chemotactic sensitivity and assume $m+\gamma-1<\alpha$. Set $d=\alpha-(m+\gamma-1)>0$. Let $M$ be the selected scalar equilibrium root satisfying $M^\alpha-\chi M^{m+\gamma-1}-1=0$ and $1\le M\le\max\{1,(1+\chi)^{1/d}\}$.
--
--   Let $T>0$ be the final time, $C\ge M$ a real initial ceiling, and $A$ a real uniform upper bound. Suppose the density $u$ is defined and jointly continuous on $\mathbb{R}\times\mathbb{R}$, with time variable $t$ and spatial variable $x$. Assume that for every $t\in[0,T]$ and every $x\in\mathbb{R}$ one has $0\le u(t,x)\le A$, and that $u(0,x)\le C$ for every $x\in\mathbb{R}$. There are no spatial boundary conditions on the real line. For every $t\in(0,T]$ and every $x\in\mathbb{R}$, assume that the time derivative $u_t$ and the first and second spatial derivatives $u_x$ and $u_{xx}$ exist and satisfy
--   $$
--   u_t=u_{xx}-\chi\bigl(m u^{m-1}u_x v_x+u^m(v-u^\gamma)\bigr)+u(1-u^\alpha).
--   $$
--   Here $u$, $v$, and their derivatives are evaluated at $(t,x)$. The chemoattractant $v$ is given by the whole-line elliptic resolvent $v(t,x)=\tfrac12\int_{\mathbb{R}}e^{-|x-y|}u(t,y)^\gamma\,dy$, where $y$ is the spatial integration variable and $v_x$ is the spatial derivative of $v$.
--
--   Under these hypotheses, the conditional estimate is
--   $$
--   u(t,x)\le M+(C-M)e^{-dt}\qquad\text{for every }t\in[0,T]\text{ and every }x\in\mathbb{R}.
--   $$
--
--   This estimate gives a spatially uniform upper envelope on the prescribed time interval. It bounds the density above the scalar equilibrium threshold by an exponentially decaying allowance determined by the initial excess $C-M$ and the exponent gap $d$.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosEquilibriumDescent.lean, lines 182-506, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_9a.hex_6a.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumDescent
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineSlab_le_chiPosEquilibriumDescent_of_positive_resolver_pde
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {T C A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : chiPosEquilibriumCeiling p ≤ C)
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
      u t x ≤ wholeLineCauchyChiPosEquilibriumDescent p C t := by sorry
