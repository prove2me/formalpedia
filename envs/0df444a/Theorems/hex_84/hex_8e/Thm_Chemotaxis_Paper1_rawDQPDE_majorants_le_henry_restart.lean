-- Prove2me | Theorems.hex_84.hex_8e.Thm_Chemotaxis_Paper1_rawDQPDE_majorants_le_henry_restart
-- name    : Chemotaxis.Paper1.rawDQPDE_majorants_le_henry_restart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:27:51.130831+00:00
-- url     : https://prove2.me/theorems/848e9120-440b-51af-8980-957d056d8dcc
-- title:
--   Conditional Henry integral bound for a difference quotient restart
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ denote the real chemotaxis parameters with flux, reaction, and elliptic source exponents $m,\alpha,\gamma\ge1$ and sensitivity $\chi\in\mathbb R$. Let $M,B,D,\eta,c,T,h,a,q,F$ be real numbers. Here $M$ is the profile bound parameter, $B$ and $D$ are auxiliary bounds in the shifted profile estimates, $\eta$ is the weight parameter, $c$ is the drift speed, $T$ is the time horizon parameter, $h$ is the spatial increment, $a$ is the restart time, $q$ is the elapsed time, and $F$ is the data magnitude. The estimate is conditional on $q>0$, $\eta\ge0$, $|h|\le1$, and $F\ge0$. For the real-valued function $x$ on $\mathbb R$, assume both $\tau\mapsto x(a+\tau)$ and $\tau\mapsto(q-\tau)^{-1/2}x(a+\tau)$ are Lebesgue integrable on $[0,q]$, where $\tau$ is elapsed integration time.
--
--   Let $K$ be the capped mild growth bound for $(\eta,c,T)$, and set $b_0=2K\eta$ and $b_1=2K\,2/\sqrt{4\pi}$. Write $Q_f$ and $Q_r$ for the square roots of the flux and shifted reaction squared-estimate constants multiplying the difference quotient. The flux constant uses $(p,M,\eta)$ and the reaction constant uses $(p,M)$. Write $P_f(z)$ for the square root of the flux squared-estimate constant multiplying the profile contribution at increment $z$, with data $(p,M,B,D,\eta,z)$. Write $P_r$ for the square root of the corresponding shifted reaction constant with data $(p,M,\eta,D)$. Assume the endpoint majorization
--   $$
--   x(a+q)\le [b_0+e^\eta(b_0+b_1q^{-1/2})]F+|\chi|\int_a^{a+q}[b_0+b_1(a+q-s)^{-1/2}][Q_fx(s)+P_f(h)F]\,ds+2K\int_a^{a+q}[Q_rx(s)+P_rF]\,ds,
--   $$
--   where $s$ is the absolute integration time. Define $A_0=e^\eta b_1F$ and $A_1=(1+e^\eta)b_0F$. Define $C_0=|\chi|b_0Q_f+2KQ_r$ and $C_1=|\chi|b_1Q_f$. Define $D_0=|\chi|b_0P_f(1)+2KP_r$ and $D_1=|\chi|b_1P_f(1)$, where $P_f(1)$ uses the unit increment. Then
--   $$
--   x(a+q)\le A_0q^{-1/2}+A_1+F(D_0q+2D_1\sqrt q)+\int_0^q[C_0+C_1(q-\tau)^{-1/2}]x(a+\tau)\,d\tau.
--   $$
--
--   This estimate puts the endpoint majorization in a restart form with explicit data terms and a history integral whose kernel has a constant part and an inverse square root part.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQScalarization.lean, lines 199-352, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c6.hex_06.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
import Definitions.hex_c8.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQScalarization
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open MeasureTheory Real Set
open scoped Interval
open Chemotaxis

theorem Chemotaxis.Paper1.rawDQPDE_majorants_le_henry_restart
    (p : CMParams) {M Brel DU eta c T h a q F : ℝ} {x : ℝ → ℝ}
    (hq : 0 < q) (heta : 0 ≤ eta) (hh : |h| ≤ 1) (hF : 0 ≤ F)
    (hx_int : IntervalIntegrable (fun τ : ℝ ↦ x (a + τ)) volume 0 q)
    (hconv_int : IntervalIntegrable
      (fun τ : ℝ ↦ (q - τ) ^ (-(1 / 2 : ℝ)) * x (a + τ)) volume 0 q)
    (hstep :
      x (a + q) ≤ rawDQHomogeneousMajorant eta c T q F +
        |p.χ| * (∫ s in a..a + q,
          rawDQFluxMajorant p M Brel DU eta c T h (x s) F (a + q - s)) +
        ∫ s in a..a + q,
          rawDQReactionMajorant p M DU eta c T (x s) F) :
    x (a + q) ≤
      rawDQHenryA0 eta c T F * q ^ (-(1 / 2 : ℝ)) +
        rawDQHenryA1 eta c T F +
        F * (rawDQHenryD0 p M Brel DU eta c T * q +
          2 * rawDQHenryD1 p M Brel DU eta c T * Real.sqrt q) +
        ∫ τ in (0 : ℝ)..q,
          (rawDQHenryC0 p M eta c T +
              rawDQHenryC1 p M eta c T *
                (q - τ) ^ (-(1 / 2 : ℝ))) * x (a + τ) := by sorry
