-- Prove2me | Theorems.hex_c9.hex_32.Thm_Chemotaxis_Paper3_Theorem_2_1_part4_intervalDomainM_physicalMass
-- name    : Chemotaxis.Paper3.Theorem_2_1_part4_intervalDomainM_physicalMass
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:48.987699+00:00
-- url     : https://prove2.me/theorems/c932f075-ed92-58d0-bdbd-f1107ef65f4a
-- title:
--   Conditional asymptotic lower bound for the chemotactic signal on the unit interval
-- statement:
--   Let the spatial domain be $(0,1)$ with closure $[0,1]$ and length one. Let $N$ be the positive integer dimension parameter entering the sensitivity threshold. Let $\alpha>0$ be the population diffusion exponent, $\gamma>0$ the signal production exponent, $m>0$ the population exponent in the chemotactic flux, $\mu>0$ the signal decay rate and $\nu>0$ the signal production coefficient. Let $a,b\geq0$ be the population growth and damping coefficients, $\beta\geq0$ the sensitivity attenuation exponent and $\chi_0$ the sensitivity amplitude. The estimate is conditional on $a=b=0$, $m=1$, $\beta\geq1$ and $0<\chi_0<\min\{\chi_\beta/2,\sqrt{\chi_\beta}\}$, where $\chi_\beta=2(2\beta-1)/\max\{2,\gamma N\}$.
--
--   For every prescribed equilibrium density $u_*>0$, consider any real-valued population and signal fields $u$ and $v$ on $\mathbb{R}\times[0,1]$ that solve the parabolic–elliptic chemotaxis system classically for all positive times, with chemotactic flux $\chi_0u^m v_x/(1+v)^\beta$ and signal equation $-v_{xx}+\mu v=\nu u^\gamma$. Here $t$ denotes time, $x$ denotes position and subscripts denote spatial derivatives. Both fields satisfy homogeneous Neumann conditions at $0$ and $1$, with the endpoint derivatives taken from within the interval. For positive times, both fields are twice continuously differentiable in space on $(0,1)$ and continuously differentiable in time at every point of $[0,1]$, with time derivatives jointly continuous on $(0,\infty)\times(0,1)$. The population is uniformly bounded in space and positive time and satisfies $u(t,x)>0$ for every $t>0$ and $x\in(0,1)$. Assume that $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$.
--
--   Let $\overline u>0$ be the eventual spatial upper bound for the population determined by the parameters and $u_*$, independently of the particular solution. Thus each qualifying solution satisfies $u(t,x)\leq\overline u$ for all $x\in[0,1]$ once $t$ is sufficiently large. Let $\kappa>0$ be the uniform lower bound for the unit-interval Neumann heat kernel on the unit time window used in the resolvent estimate, and set $C=\nu e^{-\mu}\kappa/\mu$. Then
--   $$
--   \liminf_{t\to\infty}\inf_{x\in[0,1]}v(t,x)\geq C\begin{cases}
--   u_*\overline u^{\gamma-1}, & 0<\gamma\leq1,\\
--   u_*^\gamma, & \gamma>1.
--   \end{cases}
--   $$
--
--   The estimate gives a quantitative lower bound on the long-time spatial infimum of the signal in terms of the mass of the positive-time population. The mass condition applies at every positive time and is not a constraint on the value assigned to the population at time zero.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.1, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceMinimalPhysicalMass.lean, lines 65-143, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_44.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainPersistenceMinimalPhysicalMass
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.Theorem_2_1_part4_intervalDomainM_physicalMass
    (p : CM2Params) :
    Theorem_2_1_part4_physicalMass intervalDomainM p
      (intervalDomainMPhysicalPart4Constants p) := by sorry
