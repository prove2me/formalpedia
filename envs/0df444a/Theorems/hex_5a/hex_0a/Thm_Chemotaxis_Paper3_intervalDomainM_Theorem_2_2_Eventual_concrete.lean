-- Prove2me | Theorems.hex_5a.hex_0a.Thm_Chemotaxis_Paper3_intervalDomainM_Theorem_2_2_Eventual_concrete
-- name    : Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:57.648783+00:00
-- url     : https://prove2.me/theorems/5a0a9843-5036-5454-b4d1-7cb6b571cb8b
-- title:
--   Conditional stability and instability regimes for chemotaxis on the unit interval
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on $I=[0,1]$, with population density $u(t,x)$ and chemical concentration $v(t,x)$ at time $t>0$ and position $x\in I$. The equations hold in the interior $0<x<1$.
--
--   $$
--   \begin{aligned}
--    u_t &= u_{xx}-\chi_0\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--    0 &= v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--
--   Subscripts denote partial derivatives. Both fields satisfy homogeneous Neumann conditions at $0$ and $1$ for every $t>0$, with the spatial derivatives taken from the right at $0$ and from the left at $1$. The positive real exponents $m$, $\alpha$, and $\gamma$ govern the density dependence of the chemotactic flux, logistic damping, and chemical production, respectively. The exponent $\beta\ge 0$ governs the attenuation of sensitivity by the chemical concentration, and $\chi_0$ is the real sensitivity coefficient. The coefficients $\mu,\nu>0$ are the chemical degradation and production coefficients. The coefficients $a,b\ge 0$ are the population growth and damping coefficients. The parameter family also includes a positive integer dimension parameter $N$, with no further restriction on it in this interval statement. The auxiliary real inputs $M_0$, $\overline u$, and $v_{\mathrm{low}}$ enter other sensitivity thresholds or bounds and are unrestricted here. They do not enter the critical threshold or the conditional conclusions below.
--
--   For each equilibrium population level $u_*>0$ considered below, let $v_*=(\nu/\mu)u_*^\gamma$ be the associated equilibrium chemical concentration. The Neumann eigenvalues are $\lambda_n=n^2\pi^2$ for nonnegative integers $n$, with $\pi$ the usual circle constant and $\lambda_1=\pi^2$ the first nonzero eigenvalue. For a nonconstant mode $n\ge 1$, the linearized growth rate $\sigma_n$ and the critical sensitivity $\chi_*(u_*)$ are given by
--
--   $$
--   \begin{aligned}
--   \sigma_n &= -\lambda_n-\alpha a+\frac{\chi_0\nu\gamma u_*^{m+\gamma-1}\lambda_n}{(1+v_*)^\beta(\lambda_n+\mu)},\\
--   \chi_*(u_*) &= \inf_{n\ge 1}\frac{(\lambda_n+\alpha a)(\lambda_n+\mu)(1+v_*)^\beta}{\nu\gamma u_*^{m+\gamma-1}\lambda_n}.
--   \end{aligned}
--   $$
--
--   Thus the threshold is the infimum of the sensitivities at which individual nonconstant modes have zero growth rate. Linear stability means $\sigma_n<0$ for every $n\ge 1$. Linear instability means $\sigma_n>0$ for at least one $n\ge 1$.
--
--   An admissible initial population profile $u_0$ is bounded and continuous on $I$ and strictly positive on $(0,1)$. Its distance from $u_*$ is $\|u_0-u_*\|_\infty$, where $\|f\|_\infty$ is the supremum of $|f|$ on $I$. A global classical solution satisfies the equations and boundary conditions on every finite positive time interval $(0,T)$, where $T>0$. On each such interval both fields are twice continuously differentiable in the interior spatial variable at each time and continuously differentiable in time at each point of $I$, including the endpoints, with the population time derivative jointly continuous in the interior. The initial trace requirement is uniform convergence of $u(t,\cdot)$ to $u_0$ as $t$ decreases to zero through positive times.
--
--   In each stable case below, there exist a radius $\delta>0$, a prefactor $A>0$, a decay rate $r>0$, and a starting time $t_0>0$, all chosen before the initial profile. For every admissible $u_0$ with $\|u_0-u_*\|_\infty<\delta$ and any additional restriction specified in that case, there exists a global classical solution with the stated initial trace such that
--
--   $$
--    d_{C^1}(u(t,\cdot),u_*)+d_{C^1}(v(t,\cdot),v_*)\le A e^{-rt}\qquad\text{for every }t\ge t_0.
--   $$
--
--   Here $u(t,\cdot)$ and $v(t,\cdot)$ are the spatial profiles at time $t$. The distance $d_{C^1}(f,g)$ between spatial profiles $f$ and $g$ is the sum of the supremum of their absolute difference and the supremum of the absolute spatial derivative of that difference. In the estimate, $u_*$ and $v_*$ denote constant profiles.
--
--   1. If $a>0$ and $b>0$, take $u_*=(a/b)^{1/\alpha}$. If $\chi_0<\chi_*(u_*)$, this equilibrium is linearly stable and the eventual estimate holds as quantified above, with no mass restriction on $u_0$.
--   2. If $a>0$ and $b>0$, take the same equilibrium. If $\chi_*(u_*)<\chi_0$, it is linearly unstable.
--   3. If $a=0$ and $b=0$, then for every $u_*>0$ with $\chi_0<\chi_*(u_*)$, the corresponding equilibrium is linearly stable and the eventual estimate holds as quantified above for profiles satisfying $\int_0^1 u_0(x)\,dx=u_*$. This is the equilibrium mass because the interval has length one.
--   4. If $a=0$ and $b=0$, then for every $u_*>0$ with $\chi_*(u_*)<\chi_0$, the corresponding equilibrium is linearly unstable.
--
--   The result identifies the strict sensitivity threshold separating decay of every nonconstant linear mode from growth of at least one such mode in the stated parameter regimes. Below the threshold it also gives nonlinear exponential convergence for sufficiently close admissible data, restricted to the equilibrium mass when $a=b=0$. The corrected estimate starts at a positive time rather than holding at all positive times, while the linear conclusions are unchanged.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.2, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMTheorem22MassConstraint.lean, lines 327-340, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE

theorem Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete
    (p : CM2Params) (M0 uBar vLower : ℝ) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms
        (intervalDomainMSectorialPaper3Constants p M0 uBar vLower) := by sorry
