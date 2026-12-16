-- Prove2me | Theorems.hex_60.hex_74.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:58.477891+00:00
-- url     : https://prove2.me/theorems/6074dcff-b3ba-5b1d-96ff-abe014a03d0d
-- title:
--   Conditional exponential ceiling on the whole line at critical balance
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary conditions. Let $m,\alpha,\gamma\ge 1$ be real exponents for the density factor in the chemotactic flux, the logistic reaction, and signal production, respectively. Assume that the real chemotactic sensitivity $\chi$ satisfies $0<\chi<1$ and that $\alpha=m+\gamma-1$. Let $M\ge0$ be a real strip height, let $T>0$ be a real time horizon, and let $u_0$ be a bounded uniformly continuous initial density on $\mathbb R$. Assume that the supremum norm Lipschitz coefficient of the truncated mild map, $|\chi|(2/\sqrt{4\pi})L_F(2\sqrt T)+(1+L_R)T$, is strictly less than one. Here $L_F$ and $L_R$ are the flux and logistic reaction Lipschitz constants used at strip height $M$. Let $U$ be the fixed point of this map, continuous in time on $[0,T]$ with values in the bounded uniformly continuous functions. Assume that for every $s\in[0,T]$ and every $y\in\mathbb R$ one has $0\le U(s,y)\le M$. Set $B=(1/(1-\chi))^{1/\alpha}$ and let $C\in\mathbb R$ satisfy $B\le C$ and $u_0(y)\le C$ for every $y\in\mathbb R$. Write $\widetilde U$ for $U$ extended to all real times by holding the endpoint profiles constant outside $[0,T]$.
--
--   Under these conditions, for every time $t\in[0,T)$ and every position $x\in\mathbb R$,
--
--   $$
--   \widetilde U(t,x)\le B+(C-B)\exp(-\alpha t).
--   $$
--
--   The estimate gives a spatially uniform upper comparison profile starting at $C$ and relaxing toward the critical ceiling $B$ at rate $\alpha$. It bounds the trajectory on the stated half-open interval and does not assert convergence of the trajectory itself.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyChiPosLongTimeBound.lean, lines 511-644, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5c.hex_11.Def_Chemotaxis_Paper1_WholeLineCauchyChiPosLongTimeBound
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosCeiling p C t := by sorry
