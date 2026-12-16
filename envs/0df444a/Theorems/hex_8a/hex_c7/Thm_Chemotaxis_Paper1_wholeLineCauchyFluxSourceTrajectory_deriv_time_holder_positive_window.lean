-- Prove2me | Theorems.hex_8a.hex_c7.Thm_Chemotaxis_Paper1_wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
-- name    : Chemotaxis.Paper1.wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:07.413052+00:00
-- url     : https://prove2.me/theorems/8ac7933e-a471-5f20-bd33-f4f51a7100ea
-- title:
--   Conditional temporal Hölder estimate for the spatial flux derivative
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary. Let $p=(m,\alpha,\gamma,\chi)$ be the real model parameters, with $m,\alpha,\gamma\ge1$. Here $\alpha$ is the reaction exponent and $\chi$ is the chemotactic coefficient. For a truncation level $M\ge0$, a time horizon $T\ge0$, and a bounded uniformly continuous initial profile $u_0$ on $\mathbb R$, assume that the supremum norm contraction bound $2|\chi|L_F\sqrt{T/\pi}+(1+L_R)T$ is strictly less than one. Here $L_F$ is the Lipschitz bound for the flux truncated at level $M$, and $L_R$ is the reaction Lipschitz bound associated with $\alpha$ and $M$. Let $U$ be the fixed point of the globally truncated mild map on $[0,T]$ with initial profile $u_0$, and let $F(s)$ be its truncated chemotactic flux profile at time $s$.
--
--   Let $a,b$ be the endpoints of a time window with $0<a\le b\le T$. Take real exponents $0<\theta<1$ and $0<\eta<1$ with $\eta(1+\theta)<\theta$. The estimate is conditional on $U(w)(x)\in[0,M]$ for every time $w\in[0,T]$ and every $x\in\mathbb R$. Write $D_xF(s)(x)$ for the pointwise spatial derivative of $F(s)$ at $x$, with value zero where the derivative does not exist. There exist a real temporal Hölder exponent $0<\beta\le1$ and a real constant $C\ge0$ such that for every $s\in[a,b]$, every $t\in[a,b]$, and every $x\in\mathbb R$ with the time pair satisfying $|t-s|\le1$,
--
--   $$
--   |D_xF(t)(x)-D_xF(s)(x)|\le C|t-s|^\beta.
--   $$
--
--   This estimate controls temporal increments of the spatial flux derivative uniformly over the whole spatial line for pairs of times in the window separated by at most one time unit.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityBUCTimeHolder.lean, lines 354-497, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
    (p : CMParams) {M T a b theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ C ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1 x -
            deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1 x| ≤
          C * |t - s| ^ alpha := by sorry
