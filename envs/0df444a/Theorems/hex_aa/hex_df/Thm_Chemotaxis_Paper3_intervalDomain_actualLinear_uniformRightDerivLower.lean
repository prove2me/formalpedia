-- Prove2me | Theorems.hex_aa.hex_df.Thm_Chemotaxis_Paper3_intervalDomain_actualLinear_uniformRightDerivLower
-- name    : Chemotaxis.Paper3.intervalDomain_actualLinear_uniformRightDerivLower
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:16.663849+00:00
-- url     : https://prove2.me/theorems/aadfa290-2967-5789-9f0a-c3a4f64505ca
-- title:
--   Uniform one-sided lower bound for forward difference quotients of the density by its time derivative, for the linear-flux chemotaxis system on the unit interval
-- statement:
--   Let $\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here the chemotactic flux is linear in $u$. For $T>0$ a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$ and their first spatial derivatives vanish at $x=0$ and $x=1$.
--
--   3. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and these derivatives are jointly continuous on $(0,T)\times[0,1]$. The functions $u$ and $v$ are themselves jointly continuous on $(0,T)\times[0,1]$.
--
--   4. The two equations hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   5. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ is a positive global bounded solution if it is a positive classical solution on $(0,T)$ for every $T>0$ and if there are $M\in\mathbb R$ and $t_M>0$ such that $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all $t\ge t_M$.
--
--   Let $(u,v)$ be a positive global bounded solution. Then for every $t>0$ and every $\varepsilon>0$ there is $\eta>0$ such that
--
--   $$
--   u_t(t,x)-\varepsilon\le\frac{u(t+h,x)-u(t,x)}{h}\qquad\text{for all }h\in(0,\eta)\text{ and all }x\in[0,1].
--   $$
--
--   The number $\eta$ depends on $t$ and $\varepsilon$ and not on $x$.
--
--   The result is a uniform-in-space one-sided differentiability statement. At each time $t>0$ the forward difference quotients of $u$ are bounded from below by the time derivative $u_t(t,x)$ up to an arbitrarily small error $\varepsilon$, uniformly over the compact interval $[0,1]$ and for all sufficiently small $h>0$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceActualLinearRightDeriv.lean, lines 12-90, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
import Definitions.hex_74.hex_5f.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearCompactFamily
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomain_actualLinear_uniformRightDerivLower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformRightDerivLowerOnCompact (Set.Icc (0 : ℝ) 1)
        (intervalDomainActualLinearDanskinF u)
        (intervalDomainActualLinearDanskinFt u) t := by sorry
