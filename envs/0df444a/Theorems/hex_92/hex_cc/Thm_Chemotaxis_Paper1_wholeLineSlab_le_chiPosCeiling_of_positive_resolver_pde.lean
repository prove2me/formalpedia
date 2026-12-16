-- Prove2me | Theorems.hex_92.hex_cc.Thm_Chemotaxis_Paper1_wholeLineSlab_le_chiPosCeiling_of_positive_resolver_pde
-- name    : Chemotaxis.Paper1.wholeLineSlab_le_chiPosCeiling_of_positive_resolver_pde
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:01.26483+00:00
-- url     : https://prove2.me/theorems/92cc9316-4ecc-5396-9dcb-95e467e96615
-- title:
--   Conditional exponential upper bound at the critical exponent for positive chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic forcing, respectively. This conditional estimate assumes that the chemotactic sensitivity $\chi$ satisfies $0<\chi<1$ and that $\alpha=m+\gamma-1$. Define the limiting ceiling level $K=(1-\chi)^{-1/\alpha}$. Let $T>0$ be the terminal time, $A\in\mathbb R$ a given upper bound on the slab, and $C\in\mathbb R$ an initial upper bound satisfying $K\le C$.
--
--   Let the density $u(t,x)$ be jointly continuous on $\mathbb R^2$, with time $t$ and whole-line spatial coordinate $x$. Assume $0\le u(t,x)\le A$ for every $t\in[0,T]$ and every $x\in\mathbb R$, and $u(0,x)\le C$ for every $x\in\mathbb R$. For every $t\in(0,T]$ and $x\in\mathbb R$, assume that the ordinary partial derivatives $u_t$, $u_x$, and $u_{xx}$ exist and satisfy
--   $$
--   u_t=u_{xx}-\chi\bigl(m u^{m-1}u_xv_x+u^m(v-u^\gamma)\bigr)+u(1-u^\alpha).
--   $$
--   Here $v(t,\cdot)$ is the bounded whole-line elliptic response satisfying $-v_{xx}+v=u(t,\cdot)^\gamma$, and subscripts denote differentiation in the indicated variable. Then
--   $$
--   \forall t\in[0,T]\ \forall x\in\mathbb R,\quad u(t,x)\le K+(C-K)e^{-\alpha t}.
--   $$
--
--   This estimate gives a spatially uniform upper comparison function whose excess over $K$ decreases exponentially at rate $\alpha$. The comparison concerns the ceiling and does not assert that the density approaches $K$.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyChiPosLongTimeBound.lean, lines 213-507, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5c.hex_11.Def_Chemotaxis_Paper1_WholeLineCauchyChiPosLongTimeBound
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineSlab_le_chiPosCeiling_of_positive_resolver_pde
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    {T C A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : MChi p ≤ C)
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
      u t x ≤ wholeLineCauchyChiPosCeiling p C t := by sorry
