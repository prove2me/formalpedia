-- Prove2me | Theorems.hex_d2.hex_37.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_restart_spatialDQ_identity
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_spatialDQ_identity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:25:01.581605+00:00
-- url     : https://prove2.me/theorems/d23762e9-8824-596c-96d2-bc585ae2a011
-- title:
--   Conditional moving-frame restart for spatial difference quotients
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary conditions. Let $m,\alpha,\gamma\ge1$ be real exponents for the density factor in the chemotactic flux, the logistic reaction, and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Let $M\ge0$ be a real strip height, let $T\ge0$ be a real time horizon, and let $u_0$ be a bounded uniformly continuous initial density on $\mathbb R$. Assume that the supremum norm Lipschitz coefficient of the truncated mild map, $|\chi|(2/\sqrt{4\pi})L_F(2\sqrt T)+(1+L_R)T$, is strictly less than one. Here $L_F$ and $L_R$ are the flux and logistic reaction Lipschitz constants used at strip height $M$. Let $U$ be the fixed point of this map, continuous in time on $[0,T]$ with values in the bounded uniformly continuous functions. For a real restart time $a$ and a real elapsed time $q$, assume $a>0$, $q>0$, and $a+q\le T$. Assume that for every $s\in[0,T]$ and every $y\in\mathbb R$ one has $0\le U(s,y)\le M$.
--
--   For any frame speed $c\in\mathbb R$, write $W_s(y)=U(s,y+cs)$ for the density profile in that frame at time $s$. Let $F_s$ and $R_s$ be the physical chemotactic flux before multiplication by $-\chi$ and the shifted reaction source, respectively, evaluated at the same translated positions. For a time lag $\tau\ge0$, let $H_c(\tau)$ and $G_c(\tau)$ act on a spatial profile by applying the canonical mild heat operator and its spatial gradient operator, respectively, and then evaluating at the position shifted by $c\tau$. For a real increment $d$ and a spatial function $f$, define $\Delta_d f(y)=(f(y+d)-f(y))/d$ if $d\ne0$ and $\Delta_0f(y)=0$. Under these conditions, for every $d\in\mathbb R$ and every moving-frame position $x\in\mathbb R$,
--
--   $$
--   \Delta_d W_{a+q}(x)=\bigl(H_c(q)\Delta_d W_a\bigr)(x)-\chi\int_a^{a+q}\bigl(G_c(a+q-s)\Delta_d F_s\bigr)(x)\,ds+\int_a^{a+q}\bigl(H_c(a+q-s)\Delta_d R_s\bigr)(x)\,ds.
--   $$
--
--   The identity expresses the terminal spatial difference quotient in terms of the restarted density quotient and the corresponding source quotients. It holds for finite increments, including the stated zero convention, without asserting a spatial derivative limit.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityPositiveRestartDQ.lean, lines 191-327, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_0e.hex_c6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_spatialDQ_identity
    (p : CMParams) {M T a q c d x : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hq : 0 < q) (haq : a + q ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
    let zaq : Set.Icc (0 : ℝ) T :=
      ⟨a + q, (add_pos ha hq).le, haq⟩
    spatialDifferenceQuotient d
        (fun y => (U zaq).1 (y + c * (a + q))) x =
      movingFrameHeatOp c q
        (spatialDifferenceQuotient d
          (fun y => (U za).1 (y + c * a))) x +
      (-p.χ) * (∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (spatialDifferenceQuotient d
            (wholeLineCauchyCoMovingFluxSource p c hM hT U s)) x) +
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (spatialDifferenceQuotient d
            (wholeLineCauchyCoMovingReactionSource p c hM hT U s)) x := by sorry
