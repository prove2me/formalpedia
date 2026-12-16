-- Prove2me | Theorems.hex_85.hex_f6.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_exp_floor_Ico
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_floor_Ico
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:06.601764+00:00
-- url     : https://prove2.me/theorems/85f68fff-e2cb-5828-b64e-fb5cba02a399
-- title:
--   Conditional exponential lower bound for the whole-line mild trajectory
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real parameters of the parabolic–elliptic chemotaxis system, with exponents $m,\alpha,\gamma\ge 1$ and chemotactic coefficient $\chi\le 0$. Let $M\ge 0$ be the real truncation level, $T>0$ the real time horizon, and $u_0$ the bounded uniformly continuous initial profile on $\mathbb R$. Assume that the contraction coefficient in the supremum norm satisfies $|\chi|\frac{2}{\sqrt{4\pi}}L_F(p,M)\,2\sqrt T+(1+L_R(\alpha,M))T<1$, where $L_F(p,M)$ and $L_R(\alpha,M)$ are the flux and reaction Lipschitz bounds used for the truncation. Let $u$ be the fixed point of the globally truncated mild map, continuous from $[0,T]$ into the space of bounded uniformly continuous functions on $\mathbb R$, and write $u(t,x)$ for its value at time $t$ and position $x$. Assume $0\le u(t,x)\le M$ for every $t\in[0,T]$ and every $x\in\mathbb R$. Let $C$ and $\lambda$ be real numbers satisfying $0<\lambda\le C\le 1$, with $u_0(x)\ge C$ for every $x\in\mathbb R$. Here $C$ is the initial lower level and $\lambda$ is the exponential rate. Extend $u$ in time by its value at $0$ before $0$ and by its value at $T$ after $T$, and denote the extension by $\widetilde u$. Under these assumptions the conditional bound is
--   $$
--   1+(C-1)e^{-\lambda t}\le \widetilde u(t,x)\qquad\text{for every }t\in[0,T)\text{ and every }x\in\mathbb R.
--   $$
--
--   The estimate supplies a spatially uniform lower comparison function on the half-open time interval $[0,T)$, starting at the prescribed level $C$.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeFloor.lean, lines 451-584, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_75.hex_33.Def_Chemotaxis_Paper1_UniformTwoSidedConvergence
import Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_floor_Ico
    (p : CMParams) (hχ : p.χ ≤ 0)
    {M T C lam : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hlam : 0 < lam) (hlamC : lam ≤ C) (hC1 : C ≤ 1)
    (hα : 1 ≤ p.α) (hinit : ∀ x, C ≤ u₀.1 x) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x,
      wholeLineCauchyExpFloor C lam t ≤
        (wholeLineBUCTrajectoryExtend hT.le
          (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x := by sorry
