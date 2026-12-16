-- Prove2me | Theorems.hex_af.hex_55.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_tendsto_zero_strong4
-- name    : Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_tendsto_zero_strong4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:59.889626+00:00
-- url     : https://prove2.me/theorems/af554bf7-ae1d-57b3-8143-0c2e66b124b5
-- title:
--   Convergence to zero of the logarithmic oscillation around the equilibrium level for small positive chemotactic sensitivity
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $\beta\ge0$ and $a,b>0$ be parameters and let $\chi_0>0$ be the chemotactic sensitivity.
--
--   On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Big(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Big)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here $\chi_0$ is the chemotactic sensitivity, $m$ the exponent of the density in the flux, $\beta$ the saturation exponent of the signal, $a$ and $b$ the growth and crowding rates, $\alpha$ the crowding exponent, $\mu$ the signal decay rate, $\nu$ the signal production rate and $\gamma$ the production exponent.
--
--   For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives. The functions $u$, $v$, $u_t$ and $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ is called a positive global bounded solution if $(u,v)$ is a positive classical solution on $(0,T)$ for every $T>0$, if $u>0$ on $(0,\infty)\times(0,1)$, and if there exist $M\in\mathbb R$ and $t_1\in\mathbb R$ with $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all $t\ge t_1$.
--
--   Assume
--   $$
--   m\ge1,\qquad\beta\ge1,\qquad\gamma\ge1,\qquad \alpha+1\ge m+2\gamma .
--   $$
--   Let $u_*=(a/b)^{1/\alpha}$ and $v_*=\frac\nu\mu u_*^{\gamma}$. Define the constant
--   $$
--   \Lambda=2\sqrt{\mu\sum_{k=0}^{\infty}w_k^{2}},\qquad w_k=\frac{k\pi}{\mu+k^{2}\pi^{2}} .
--   $$
--   Put $\Theta(s)=s^{s}(1+s)^{-(1+s)}$ and
--   $$
--   \bar\chi=\begin{cases}\dfrac{a}{2\mu\,\Theta(\beta-1)},& m=1,\\[2mm]\dfrac{b}{\mu\,\Theta(\beta-1)},& m\ne1,\end{cases}
--   \qquad
--   \underline v=\begin{cases}\dfrac\nu\mu\Big(\dfrac a{2b}\Big)^{\gamma/\alpha},& m=1,\\[2mm]\dfrac\nu\mu\Big(\min\Big\{1,\Big(\dfrac a{2b}\Big)^{\max\{1/(m-1),\,1/\alpha\}}\Big\}\Big)^{\gamma},& m\ne1,\end{cases}
--   $$
--   $$
--   \chi_3=\frac{a}{\nu\,u_*^{\,m+\gamma-1}}\cdot\frac{1}{2+\beta\,v_*\,\Lambda^{2}},\qquad
--   \chi_4=\min\Big\{\bar\chi,\ (1+\underline v)^{\beta}\,\chi_3\Big\}.
--   $$
--   Assume the smallness condition
--   $$
--   0<\chi_0<\chi_4 .
--   $$
--   Let $(u,v)$ be a positive global bounded solution. For $t>0$ put
--   $$
--   \ell(t)=\ln\max\Big\{u_*,\ \sup_{x\in[0,1]}u(t,x)\Big\}-\ln\min\Big\{u_*,\ \inf_{x\in[0,1]}u(t,x)\Big\}.
--   $$
--   Then
--   $$
--   \ell(t)\longrightarrow0\qquad\text{as }t\to\infty .
--   $$
--
--   The result states that, for every positive global bounded solution in the parameter regime above and with chemotactic sensitivity below the explicit threshold $\chi_4$, the logarithmic oscillation of the density around the equilibrium level $u_*$, measured by the clamped maximum and minimum over $[0,1]$, tends to zero. The threshold $\chi_4$ depends only on the parameters.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleGlobal.lean, lines 681-761, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_45.hex_17.Def_Chemotaxis_Paper3_IntervalDomainRectangleLogGap
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_tendsto_zero_strong4
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hβ : 1 ≤ p.β) (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + 2 * p.γ)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong4Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    Tendsto
      (intervalDomain_rectangleLogGap
        (positiveEquilibrium p ⟨ha, hb⟩).1 u)
      atTop (nhds 0) := by sorry
