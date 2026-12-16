-- Prove2me | Theorems.hex_b6.hex_62.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedGlobalBounds_correctedTheorem13_intervalDomainM
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:09.531576+00:00
-- url     : https://prove2.me/theorems/b6629db4-ccc5-583e-bace-7cbec01ca80f
-- title:
--   Conditional existence, boundedness, and global continuation for chemotaxis on the unit interval
-- statement:
--   Let $N=1$ be the spatial dimension, let $x\in[0,1]$ denote position, and let $t$ denote time. The real-valued functions $u$ and $v$ denote the population density and chemical concentration, respectively. The exponent $m>0$ governs the density dependence of the chemotactic flux, $\beta\ge 0$ governs its attenuation by the chemical, and $\chi_0>0$ is the chemotactic sensitivity coefficient. The logistic reaction has growth coefficient $a>0$, damping coefficient $b>0$, and damping exponent $\alpha>0$. The chemical has removal coefficient $\mu>0$, production coefficient $\nu>0$, and production exponent $\gamma>0$. For a finite horizon $T>0$, the equations and boundary conditions are
--
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_{xx}u-\chi_0\partial_x\!\left(\frac{u^m\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha), && 0<t<T,\quad 0<x<1,\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma, && 0<t<T,\quad 0<x<1,\\
--   \partial_x u &= \partial_x v=0, && 0<t<T,\quad x\in\{0,1\}.
--   \end{aligned}
--   $$
--
--   Here $\partial_t$ denotes time differentiation and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. The homogeneous Neumann conditions use the one-sided spatial derivatives from within the interval. Classical solutions satisfy $u(t,x)>0$ and $v(t,x)\ge 0$ for every $0<t<T$ and every $x\in[0,1]$. Both spatial profiles are twice continuously differentiable on $(0,1)$ at each such time, and both time profiles are continuously differentiable on $(0,T)$ at each point of $[0,1]$, with joint continuity of the population time derivative on the open space-time cylinder.
--
--   The conclusions are conditional on at least one of the following four logistic dominance alternatives. Set $A=\max\{\alpha-2,0\}$ and $q_*=\max\{1,\alpha/2\}$. Let $K$ be the lower limit of the unit-interval critical profile in the real exponent $q$ as $q$ approaches $q_*$ from above. For a nonnegative real argument $s$, set $\Psi(s)=(s/(1+s))^{1+s}$ and $\Theta(s)=s^s(1+s)^{-(1+s)}$.
--
--   $$
--   \begin{aligned}
--   \text{(i)}\quad &0\le\beta,\quad m+\gamma-1<\alpha,\\
--   \text{(ii)}\quad &\tfrac12\le\beta,\quad 2m+\gamma-2<\alpha,\\
--   \text{(iii)}\quad &0\le\beta,\quad \alpha=m+\gamma-1,\quad
--   \left(A=0\ \text{or}\ \chi_0<\frac{(A+2m)b}{A\bigl(\nu+\Psi(\beta)K\bigr)}\right),\\
--   \text{(iv)}\quad &\tfrac12\le\beta,\quad \alpha=2m+\gamma-2,\quad 2-2m<q_*,\quad
--   \left(A=0\ \text{or}\ \chi_0<\sqrt{\frac{8b}{A\,\Theta(2\beta-1)K}}\right).
--   \end{aligned}
--   $$
--
--   The corrected fourth alternative adds the strict exponent restriction $2-2m<q_*$ to the printed threshold condition.
--
--   1. For every bounded continuous real-valued initial density $u_0$ on $[0,1]$ with a uniform positive lower bound, there exist a finite $T>0$ and a classical solution $(u,v)$ on that horizon with initial trace $u_0$ and with $u$ uniformly bounded before $T$. For each such $u_0$, every classical solution on any finite horizon $T>0$ with that same trace also has $u$ uniformly bounded before $T$. A uniform positive lower bound means that some $\eta>0$ satisfies $u_0(x)\ge\eta$ for all $x\in[0,1]$. The initial trace means that for every $\varepsilon>0$ there exists $\delta>0$ such that $\|u(t,\cdot)-u_0\|_\infty<\varepsilon$ for every $0<t<\delta$ within the solution interval. Uniform boundedness before $T$ means that some real constant $M$ satisfies $\|u(t,\cdot)\|_\infty\le M$ for all $0<t<T$, where $\|f\|_\infty=\sup_{x\in[0,1]}|f(x)|$ for a spatial profile $f$.
--
--   2. Under the additional assumption $m\ge1$, for every such $u_0$ at least one maximal continuation exists, and every maximal continuation is global and eventually uniformly bounded in $u$. A global continuation is classical on every finite positive horizon and has the prescribed initial trace. Eventual uniform boundedness means that there exist real constants $M$ and $t_0>0$ such that $\|u(t,\cdot)\|_\infty\le M$ for every $t\ge t_0$. A finite maximal continuation would instead have a finite maximal horizon $T_{\max}>0$, the same classical solution and trace requirements, and either values of $u$ above every real bound or values below every positive threshold at points with $0<t<T_{\max}$ and $0<x<1$. When $m\ge1$, a finite maximal continuation would have to satisfy the upper unboundedness alternative specifically.
--
--   The finite-horizon conclusion gives both existence and an upper bound for each classical branch. The maximal-continuation conclusion excludes finite termination when $m\ge1$ and gives an eventual uniform bound for the population density on every resulting global branch.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Theorem 1.3, PDF p. 8.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean, lines 141-160, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_50.hex_71.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM
    (p : CM2Params) (hN : p.N = 1) :
    CorrectedTheorem_1_3_OneDimensional p := by sorry
