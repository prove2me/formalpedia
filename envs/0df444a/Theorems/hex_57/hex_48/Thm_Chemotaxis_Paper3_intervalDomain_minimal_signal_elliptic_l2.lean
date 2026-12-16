-- Prove2me | Theorems.hex_57.hex_48.Thm_Chemotaxis_Paper3_intervalDomain_minimal_signal_elliptic_l2
-- name    : Chemotaxis.Paper3.intervalDomain_minimal_signal_elliptic_l2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:26:08.234107+00:00
-- url     : https://prove2.me/theorems/5748a7d0-b207-5110-9e86-5e964412cd7e
-- title:
--   Conditional elliptic bound for the squared population deviation on the unit interval
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical parabolic–elliptic chemotaxis solution on the closed interval $[0,1]$. Let $s$ denote time and $x$ the spatial coordinate. For every $s\in(0,T)$, assume $u(s,x)>0$ and $v(s,x)\ge 0$ for every $x\in[0,1]$. In the interior $0<x<1$, the population equation consists of diffusion $\partial_{xx}u$, the chemotactic term $-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_xv\bigr)$, and the reaction $u(a-bu^\alpha)$, while the signal satisfies $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Both fields have zero normal derivative at $x=0$ and $x=1$ for every $s\in(0,T)$. Here $\partial_x$ and $\partial_{xx}$ denote the first and second spatial derivatives. The model parameters include a positive integer $N$, positive real exponents $\alpha$, $\gamma$, and $m$ for the reaction, signal production, and population factor in the chemotactic flux, respectively, and a nonnegative real exponent $\beta$ for signal attenuation in the flux. The signal decay and production coefficients $\mu$ and $\nu$ are positive. The reaction coefficients $a$ and $b$ are nonnegative, and the chemotactic coefficient $\chi_0$ is real with no sign restriction. The bound is conditional on $\gamma=1$ and on the choice of a spatially constant equilibrium $(u_*,v_*)$ with $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. For every $t\in(0,T)$, define the signal energy by $E_v(t)=\int_0^1\bigl(\mu[v(t,x)-v_*]^2+|\partial_xv(t,x)|^2\bigr)\,dx$, where $dx$ denotes spatial integration. Then
--   $$
--   \nu^2\int_0^1 [u(t,x)-u_*]^2\,dx\le 2\mu E_v(t)+2\int_0^1 |\partial_{xx}v(t,x)|^2\,dx.
--   $$
--
--   The estimate bounds the squared spatial $L^2$ deviation of the population from equilibrium, weighted by $\nu^2$, by the signal energy and the squared spatial $L^2$ norm of the signal curvature at the same time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalSignalEnergy.lean, lines 1509-1624, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomain_minimal_signal_elliptic_l2
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    p.ν ^ 2 * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) ^ 2) ≤
      2 * p.μ * chemotaxisSignalEnergy intervalDomain p.μ vStar v t +
        2 * (∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) := by sorry
