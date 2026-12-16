-- Prove2me | Theorems.hex_49.hex_47.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:09.163812+00:00
-- url     : https://prove2.me/theorems/4947b616-d4d4-5b25-9875-bfd76ad62c35
-- title:
--   Conditional descent toward the exact positive-sensitivity ceiling on the whole line
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary conditions. Let $m,\alpha,\gamma\ge1$ be real exponents for the density factor in the chemotactic flux, the logistic reaction, and signal production, respectively. Assume that the real chemotactic sensitivity satisfies $\chi>0$ and that $m+\gamma-1<\alpha$. Let $M\ge0$ be a real strip height, let $T>0$ be a real time horizon, and let $u_0$ be a bounded uniformly continuous initial density on $\mathbb R$. Assume that the supremum norm Lipschitz coefficient of the truncated mild map, $|\chi|(2/\sqrt{4\pi})L_F(2\sqrt T)+(1+L_R)T$, is strictly less than one. Here $L_F$ and $L_R$ are the flux and logistic reaction Lipschitz constants used at strip height $M$. Let $U$ be the fixed point of this map, continuous in time on $[0,T]$ with values in the bounded uniformly continuous functions. Assume that for every $s\in[0,T]$ and every $y\in\mathbb R$ one has $0\le U(s,y)\le M$. Let $B_*$ be the selected exact scalar equilibrium ceiling for this positive-sensitivity supercritical regime and let $\lambda$ be its associated supercritical exponential relaxation rate. Let $C\in\mathbb R$ satisfy $B_*\le C$ and $u_0(y)\le C$ for every $y\in\mathbb R$. Write $\widetilde U$ for $U$ extended to all real times by holding the endpoint profiles constant outside $[0,T]$.
--
--   Under these conditions, for every time $t\in[0,T)$ and every position $x\in\mathbb R$,
--
--   $$
--   \widetilde U(t,x)\le B_*+(C-B_*)\exp(-\lambda t).
--   $$
--
--   The estimate gives a spatially uniform upper comparison profile based on the exact supercritical equilibrium ceiling. The exponential relaxation describes the bound, not the asymptotic behavior of the trajectory.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosEquilibriumDescent.lean, lines 510-651, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_9a.hex_6a.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumDescent
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosEquilibriumDescent p C t := by sorry
