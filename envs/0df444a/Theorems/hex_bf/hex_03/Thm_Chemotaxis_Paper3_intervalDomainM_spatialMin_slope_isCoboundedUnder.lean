-- Prove2me | Theorems.hex_bf.hex_03.Thm_Chemotaxis_Paper3_intervalDomainM_spatialMin_slope_isCoboundedUnder
-- name    : Chemotaxis.Paper3.intervalDomainM_spatialMin_slope_isCoboundedUnder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:14.253589+00:00
-- url     : https://prove2.me/theorems/bf03c558-f3ec-5f91-8f47-e439d865fc98
-- title:
--   Boundedness from below of the right difference quotients of the spatial minimum for a bounded positive global solution of the general-power chemotaxis system
-- statement:
--   Fix parameters $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$. The functions $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A positive classical solution is called global if it is a positive classical solution on $(0,T)$ for every $T>0$. A global solution $(u,v)$ is called a positive global bounded solution if in addition $u(t,x)>0$ for all $t>0$ and $x\in(0,1)$, and there exists $M$ such that $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$.
--
--   For such a solution let $\underline u(t)=\inf_{x\in[0,1]}u(t,x)$ be the spatial minimum at time $t>0$. Let $(u,v)$ be a positive global bounded solution and let $t>0$. Then there exists a real number $B_t$ with the following property. Every real number $A$ for which
--
--   $$
--   \frac{\underline u(t+h)-\underline u(t)}{h}\ge A\qquad\text{for all sufficiently small } h>0
--   $$
--
--   satisfies $A\le B_t$.
--
--   In other words, the set of eventual lower bounds of the right difference quotients of $\underline u$ at $t$ is bounded above, so the lower right Dini derivative of $\underline u$ at $t$, with values in $[-\infty,\infty]$, is less than $+\infty$.
--
--   The result is a one-sided regularity statement for the spatial minimum of a bounded positive global solution. It excludes difference quotients of $\underline u$ at a positive time that tend to $+\infty$ as $h\to0^{+}$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMSlopeBounds.lean, lines 94-174, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_spatialMin_slope_isCoboundedUnder
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      IsCoboundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h) := by sorry
