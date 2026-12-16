-- Prove2me | Theorems.hex_d2.hex_ae.Thm_Chemotaxis_Paper3_Theorem_2_1_corrected_intervalDomainM
-- name    : Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:58:18.181947+00:00
-- url     : https://prove2.me/theorems/d2aefc3a-d678-5281-9e85-33ede515cd8f
-- title:
--   Conditional persistence bounds for parabolic–elliptic chemotaxis on the unit interval
-- statement:
--   Fix a positive integer $N$, positive real parameters $\alpha,\gamma,m,\mu,\nu$, nonnegative real parameters $a,b,\beta$, and a real sensitivity coefficient $\chi_0$. The spatial interior is $(0,1)$ and its closure is $[0,1]$, of length one. The parameter $N$ enters the sensitivity threshold below and does not change the spatial interval. For time $t>0$ and position $x\in(0,1)$, the population density $u$ and the chemical concentration $v$ satisfy
--   $$
--   \begin{aligned}
--   u_t&=u_{xx}-\chi_0\,\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0&=v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Here subscripts denote partial derivatives, $m$ is the density exponent in the chemotactic flux, and $\beta$ governs the attenuation of sensitivity by the chemical concentration. The coefficients $a$ and $b$ govern population growth and damping, with damping exponent $\alpha$. The coefficients $\mu$ and $\nu$ govern chemical removal and production, with production exponent $\gamma$. Both fields satisfy homogeneous Neumann conditions at $x=0$ and $x=1$ for every $t>0$, with the endpoint derivatives taken from inside the interval.
--
--   Each assertion is conditional and concerns an already existing global classical solution. The density has a bounded continuous initial datum as its initial trace and is uniformly bounded in space for all positive times. Both fields are twice continuously differentiable in space on $(0,1)$ at each positive time and continuously differentiable in time at each point of $[0,1]$, with jointly continuous time derivatives on the open space–time cylinder. The positivity hypothesis is $u(t,x)>0$ for every $t>0$ and $x\in(0,1)$. It does not impose a positive spatial infimum at each fixed time. For either field $w$, define its asymptotic spatial lower envelope by
--   $$
--   L_w=\liminf_{t\to\infty}\inf_{x\in[0,1]}w(t,x).
--   $$
--   Write $T_\beta=\Theta(\beta-1)$ for the prescribed scalar sensitivity factor at argument $\beta-1$ used in the two positive-reaction bounds.
--
--   1. If either $a=b=0$ or $a>0$ and $b>0$, and if $m\ge1$, then for every such solution there exists a number $\delta>0$, which may depend on the solution, such that
--   $$
--   \delta\le L_u,\qquad \frac{\nu}{\mu}L_u^\gamma\le L_v.
--   $$
--
--   2. If $a>0$, $b>0$, $m=1$, $\beta\ge1$, and $0<\chi_0<a/(\mu T_\beta)$, then every such solution satisfies
--   $$
--   \ell_1\le L_u,\qquad \frac{\nu}{\mu}\ell_1^\gamma\le L_v,\qquad
--   \ell_1=\left(\frac{a-\chi_0\mu T_\beta}{b}\right)^{1/\alpha}.
--   $$
--   Here $\ell_1$ is the density lower bound for linear density dependence in the chemotactic flux.
--
--   3. If $a>0$, $b>0$, $m>1$, $\beta\ge1$, and $\chi_0>0$, then every such solution satisfies
--   $$
--   \ell_m\le L_u,\qquad \frac{\nu}{\mu}\ell_m^\gamma\le L_v,\qquad
--   \ell_m=\left(\min\left\{1,\frac{a}{b+\chi_0\mu T_\beta}\right\}\right)^{\max\{1/(m-1),1/\alpha\}}.
--   $$
--   Here $\ell_m$ is the density lower bound for the nonlinear flux regime.
--
--   4. Suppose $a=b=0$, $m=1$, $\beta\ge1$, and
--   $$
--   0<\chi_0<\min\{q/2,\sqrt q\},\qquad q=\frac{2(2\beta-1)}{\max\{2,\gamma N\}}.
--   $$
--   For every prescribed equilibrium density $s>0$ and every such solution satisfying $\int_0^1u(t,x)\,dx=s$ for every $t>0$, one has
--   $$
--   \mathcal L(c,\gamma,s,U(s))\le L_v,\qquad c=\frac{\nu e^{-\mu}}{\mu}\,K>0.
--   $$
--   Here $q$ determines the sensitivity restriction, $U(s)$ is a common eventual spatial upper bound for the density at the fixed parameters and mass $s$, and the time after which it applies may depend on the solution. The constant $K>0$ is the unit-time-window lower bound for the Neumann heat kernel on the interval. The function $\mathcal L$ denotes the prescribed quantitative chemical lower-bound expression with inputs given by the positive elliptic resolvent coefficient $c$, the source exponent $\gamma$, the mass $s$, and the eventual density bound $U(s)$.
--
--   The theorem bounds the long-time spatial infima of existing solutions under four distinct parameter regimes. Its first assertion is restricted to reaction coefficients that are either both zero or both strictly positive. Its last assertion uses mass at every positive time rather than mass specified only at time zero, and gives a chemical lower bound common to solutions with that prescribed positive-time mass.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.1, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainTheorem21CorrectedPersistence.lean, lines 30-40, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_55.hex_0a.Def_Chemotaxis_Paper3_IntervalDomainTheorem21CorrectedPersistence
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain

theorem Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM
    (p : CM2Params) :
    Theorem_2_1_corrected intervalDomainM p
      (intervalDomainMPhysicalPart4Constants p) := by sorry
