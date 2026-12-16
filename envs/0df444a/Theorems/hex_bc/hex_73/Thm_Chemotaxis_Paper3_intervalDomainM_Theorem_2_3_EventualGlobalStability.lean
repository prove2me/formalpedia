-- Prove2me | Theorems.hex_bc.hex_73.Thm_Chemotaxis_Paper3_intervalDomainM_Theorem_2_3_EventualGlobalStability
-- name    : Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:02:01.836957+00:00
-- url     : https://prove2.me/theorems/bc737977-eebd-5467-a0fc-ab011cf910a6
-- title:
--   Conditional global attraction and eventual exponential stability on the Neumann unit interval
-- statement:
--   Let $u(t,x)$ denote the population density and $v(t,x)$ the chemical concentration at time $t$ and position $x$. The system is posed on $(0,1)$, with both fields defined on $[0,1]$ and homogeneous Neumann conditions at $0$ and $1$ for every positive time. The spatial derivatives in these endpoint conditions are taken from within the interval. The nonlinear chemotactic flux is $u^m v_x/(1+v)^\beta$, where $v_x$ is the spatial derivative of $v$, $m$ is the density exponent, and $\beta$ is the sensitivity exponent. The parameter set consists of a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$, with $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. The spatial domain is the unit interval regardless of the value of $N$. Here $a$ and $b$ are the population reaction coefficients, $\alpha$ determines the positive equilibrium density when both coefficients are positive, $\gamma$ is the signal production exponent, $\mu$ and $\nu$ are the signal loss and production coefficients, respectively, and $\chi_0$ is the chemotactic coefficient. The conclusions are conditional on $\chi_0\le 0$ and $m\ge 1$.
--
--   The conclusions concern already existing global classical solutions with $u$ uniformly bounded and with $u(t,x)>0$ for every $t>0$ and $x\in(0,1)$. This positivity requirement does not impose a positive spatial lower bound. Admissible initial density profiles are bounded and continuous on $[0,1]$. At positive times both fields are twice continuously differentiable in space in the interior. At each point of $[0,1]$ they are continuously differentiable in time for $t>0$, and their time derivatives are jointly continuous on the open space-time domain.
--
--   1. If $a>0$ and $b>0$, set $u_*=(a/b)^{1/\alpha}$ and $v_*=(\nu/\mu)u_*^\gamma$. For every solution in the stated class, $u(t,\cdot)$ converges uniformly to $u_*$ on $[0,1]$ as $t\to\infty$. For each such solution there exist a constant $C>0$, a decay rate $\lambda>0$, and a starting time $t_0>0$ for which the estimate below holds.
--
--   2. If $a=b=0$, fix any $u_*>0$ and set $v_*=(\nu/\mu)u_*^\gamma$. For every solution in the stated class satisfying $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$, the density $u(t,\cdot)$ converges uniformly to $u_*$ on $[0,1]$ as $t\to\infty$. The integral is the population mass, and its prescribed value equals the target density because the interval has length one. For each such solution there exist a constant $C>0$, a decay rate $\lambda>0$, and a starting time $t_0>0$ for which the same estimate holds.
--
--   In both cases $u_*$ and $v_*$ are the constant equilibrium density and concentration. Write $\|f\|_{C^1}=\sup_{x\in[0,1]}|f(x)|+\sup_{x\in[0,1]}|f_x(x)|$ for the sum of the spatial supremum of the absolute value of a profile $f$ and that of its spatial derivative. The exponential estimate is
--   $$
--   \|u(t,\cdot)-u_*\|_{C^1}+\|v(t,\cdot)-v_*\|_{C^1}\le C\exp(-\lambda t)\qquad\text{for every }t\ge t_0.
--   $$
--
--   The result separates qualitative uniform attraction of the density from eventual exponential convergence of both fields. The exponential bound is eventual rather than an all-time estimate, and its constants may depend on the solution. When $a=b=0$, the mass at every positive time selects the equilibrium within the family of positive constant states.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.3, PDF p. 11.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMTheorem23Eventual.lean, lines 206-217, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability
    (p : CM2Params) :
    Theorem_2_3_EventualGlobalStability
      intervalDomainM p intervalDomainMSectorialStabilityNorms := by sorry
