-- Prove2me | Theorems.hex_b2.hex_f8.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:37.340198+00:00
-- url     : https://prove2.me/theorems/b2f86841-ac39-5999-8131-c379a0de5df7
-- title:
--   Conditional moving-frame mild restart on the whole line
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary conditions. Let $m,\alpha,\gamma\ge1$ be real exponents for the density factor in the chemotactic flux, the logistic reaction, and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Let $M\ge0$ be a real strip height, let $T\ge0$ be a real time horizon, and let $u_0$ be a bounded uniformly continuous initial density on $\mathbb R$. Assume that the supremum norm Lipschitz coefficient of the truncated mild map, $|\chi|(2/\sqrt{4\pi})L_F(2\sqrt T)+(1+L_R)T$, is strictly less than one. Here $L_F$ and $L_R$ are the flux and logistic reaction Lipschitz constants used at strip height $M$. Let $U$ be the fixed point of this map, continuous in time on $[0,T]$ with values in the bounded uniformly continuous functions. For a real restart time $a$ and a real elapsed time $h$, assume $a>0$, $h>0$, and $a+h\le T$. Assume that for every $s\in[0,T]$ and every $y\in\mathbb R$ one has $0\le U(s,y)\le M$.
--
--   For any frame speed $c\in\mathbb R$, write $W_s(y)=U(s,y+cs)$ for the density profile in that frame at time $s$. Let $F_s$ and $R_s$ be the physical chemotactic flux before multiplication by $-\chi$ and the shifted reaction source, respectively, evaluated at the same translated positions. For a time lag $\tau\ge0$, let $H_c(\tau)$ and $G_c(\tau)$ act on a spatial profile by applying the canonical mild heat operator and its spatial gradient operator, respectively, and then evaluating at the position shifted by $c\tau$. Under these conditions, at every moving-frame position $x\in\mathbb R$,
--
--   $$
--   W_{a+h}(x)=\bigl(H_c(h)W_a\bigr)(x)-\chi\int_a^{a+h}\bigl(G_c(a+h-s)F_s\bigr)(x)\,ds+\int_a^{a+h}\bigl(H_c(a+h-s)R_s\bigr)(x)\,ds.
--   $$
--
--   The identity restarts the moving-frame mild representation from the actual density profile at time $a$. It separates propagation of that profile from the flux and reaction contributions accumulated over the restart interval.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRestart.lean, lines 803-936, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity
    (p : CMParams) {M T a h c x : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hh : 0 < h) (hah : a + h ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hh.le).trans hah⟩
    let zah : Set.Icc (0 : ℝ) T :=
      ⟨a + h, (add_pos ha hh).le, hah⟩
    (U zah).1 (x + c * (a + h)) =
      movingFrameHeatOp c h
        (fun y => (U za).1 (y + c * a)) x +
      (-p.χ) * (∫ s in a..(a + h),
        movingFrameHeatGradOp c (a + h - s)
          (wholeLineCauchyCoMovingFluxSource p c hM hT U s) x) +
      ∫ s in a..(a + h),
        movingFrameHeatOp c (a + h - s)
          (wholeLineCauchyCoMovingReactionSource p c hM hT U s) x := by sorry
