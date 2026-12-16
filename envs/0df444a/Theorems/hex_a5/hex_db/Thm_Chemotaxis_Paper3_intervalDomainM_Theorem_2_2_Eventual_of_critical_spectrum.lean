-- Prove2me | Theorems.hex_a5.hex_db.Thm_Chemotaxis_Paper3_intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum
-- name    : Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:56.793829+00:00
-- url     : https://prove2.me/theorems/a5dbdbba-bcd8-5c82-9ae0-cb79675fb7b7
-- title:
--   Conditional linear stability and instability with eventual exponential convergence on the Neumann unit interval
-- statement:
--   Fix a positive integer dimension parameter $N$ in the model data, with the spatial domain in this result fixed to the one-dimensional interval $[0,1]$. Let $\alpha,\gamma,m,\mu,\nu>0$, let $a,b,\beta\ge 0$, and let $\chi_0\in\mathbb R$. Here $a$ and $b$ are the growth and damping coefficients, $\alpha$ is the damping exponent, $\gamma$ is the signal production exponent, $\mu$ and $\nu$ are the signal removal and production coefficients, $m$ is the density exponent in the chemotactic flux, $\beta$ is the signal attenuation exponent, and $\chi_0$ is the chemotactic sensitivity. For the population density $u(t,x)$ and signal concentration $v(t,x)$ at time $t>0$ and position $x\in(0,1)$, the system is
--   $$
--   \begin{aligned}
--    u_t&=u_{xx}-\chi_0\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--    0&=v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Subscripts denote partial derivatives. Both first spatial derivatives vanish at $x=0$ and $x=1$ for every $t>0$, with the endpoint conditions interpreted using one-sided derivatives from within the interval.
--
--   The result is conditional on the critical sensitivity function $\chi_*$ agreeing at every positive constant density $s$ with the infimum of the nonzero Neumann mode thresholds evaluated at the corresponding constant signal $q=(\nu/\mu)s^\gamma$. With $n$ a nonnegative integer and $\lambda_n=n^2\pi^2$ the Neumann eigenvalues, whose first positive value is $\pi^2$, this calibration is
--   $$
--   \chi_*(s)=\inf_{n\ge 1}\frac{(\lambda_n+a\alpha)(1+q)^\beta(\mu+\lambda_n)}{\nu\gamma\,s^{m+\gamma-1}\lambda_n},\qquad s>0,\quad q=\frac{\nu}{\mu}s^\gamma.
--   $$
--   At a constant equilibrium $(s,q)$, the growth rate of mode $n\ge 1$ is
--   $$
--   \sigma_n=-\lambda_n+\frac{\chi_0\nu\gamma\,s^{m+\gamma-1}\lambda_n}{(1+q)^\beta(\mu+\lambda_n)}-a\alpha.
--   $$
--   Linear stability means $\sigma_n<0$ for every $n\ge 1$. Linear instability means $\sigma_n>0$ for at least one $n\ge 1$. Neither definition tests the constant mode $n=0$.
--
--   In the nonlinear conclusions, admissible initial densities $u_0$ are bounded and continuous on $[0,1]$ and strictly positive on $(0,1)$. A global classical solution satisfies the equations and the endpoint conditions on every finite positive time interval, with $u>0$ and $v\ge 0$ on the closed spatial interval at positive times. Its spatial profiles are twice continuously differentiable in the interior and its time slices are continuously differentiable at each spatial point, including the endpoints. The initial trace condition means $\|u(t,\cdot)-u_0\|_\infty\to 0$ as $t\downarrow 0$, where $\|\cdot\|_\infty$ denotes the supremum of the absolute value on $[0,1]$. The eventual exponential estimate is
--   $$
--   \|u(t,\cdot)-s\|_{C^1}+\|v(t,\cdot)-q\|_{C^1}\le A e^{-rt}\qquad\text{for every }t\ge t_0.
--   $$
--   Here the $C^1$ distance sums the supremum of the absolute profile difference and the supremum of the absolute first spatial derivative of that difference. The constants $A>0$, $r>0$, and $t_0>0$ are the amplitude, decay rate, and starting time, respectively, and $\delta>0$ is the initial supremum-distance tolerance.
--
--   1. If $a>0$ and $b>0$, take $s=(a/b)^{1/\alpha}$ and $q=(\nu/\mu)s^\gamma$. If $\chi_0<\chi_*(s)$, the equilibrium is linearly stable. There exist $\delta>0$, $A>0$, $r>0$, and $t_0>0$, chosen before the initial density, such that every admissible $u_0$ with $\|u_0-s\|_\infty<\delta$ admits a global classical solution with the stated initial trace and exponential estimate.
--   2. If $a>0$ and $b>0$, the same equilibrium is linearly unstable whenever $\chi_*(s)<\chi_0$.
--   3. If $a=b=0$, fix any $s>0$ and set $q=(\nu/\mu)s^\gamma$. If $\chi_0<\chi_*(s)$, the equilibrium is linearly stable. There exist $\delta>0$, $A>0$, $r>0$, and $t_0>0$, chosen before the initial density, such that every admissible $u_0$ with $\|u_0-s\|_\infty<\delta$ and $\int_0^1 u_0(x)\,dx=s$ admits a global classical solution with the stated initial trace and exponential estimate. The integral condition prescribes the mass of the selected equilibrium because the interval has length one.
--   4. If $a=b=0$, then for every $s>0$ the equilibrium $(s,(\nu/\mu)s^\gamma)$ is linearly unstable whenever $\chi_*(s)<\chi_0$.
--
--   The result uses the calibrated threshold to separate decay of all nonconstant linear modes from growth of at least one such mode. Below the threshold it also gives eventual nonlinear convergence for small perturbations in the two stated parameter regimes, with matching initial mass required in the absence of growth and damping. Unlike the printed formulation, this eventual version requires the nonlinear estimate only from a common positive time $t_0$ onward and leaves the linear conclusions unchanged. It asserts no conclusion at threshold equality or when exactly one of $a$ and $b$ vanishes.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.2, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMTheorem22MassConstraint.lean, lines 298-325, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE

theorem Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum
    (p : CM2Params)
    (C : Paper3Constants intervalDomainM p)
    (hC : Paper3ConstantsUsesCriticalSpectrum
      unitIntervalNeumannSpectrum p C) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms C := by sorry
