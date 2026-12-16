-- Prove2me | Theorems.hex_59.hex_e9.Thm_Chemotaxis_Paper3_weakRestartM_fullNonlinearRemainderCoeff_uniform_L2_of_solution
-- name    : Chemotaxis.Paper3.weakRestartM_fullNonlinearRemainderCoeff_uniform_L2_of_solution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:12:16.5935+00:00
-- url     : https://prove2.me/theorems/59e918fb-3351-5c31-bea6-28cd40f31f92
-- title:
--   Conditional uniform square-summability bound for the full nonlinear remainder on the open latter half of a restart window
-- statement:
--   Let $N$ be the positive integer parameter of the model and take the spatial domain to be $[0,1]$. The real model parameters satisfy $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$, with $\chi_0\in\mathbb R$. Here $a$ and $b$ are the logistic growth and damping coefficients, $\alpha$ is the logistic exponent, $\gamma$ is the signal production exponent, $\nu$ and $\mu$ are the signal production and decay coefficients, $m$ is the cell density exponent in the flux, and $\chi_0$ and $\beta$ are the sensitivity amplitude and attenuation exponent. Let $u(t,x)$ and $v(t,x)$ be the cell density and signal concentration of a classical solution up to time $H>0$. For every $0<t<H$ they satisfy $u(t,x)>0$ and $v(t,x)\ge 0$ on the closed interval. At every such time and every $0<x<1$ the equations are
--   $$
--   u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives, and $u_x=v_x=0$ at both endpoints for $0<t<H$. Let $(u_\ast,v_\ast)$ be a spatially constant equilibrium with $u_\ast>0$, $v_\ast\ge 0$, $u_\ast(a-bu_\ast^\alpha)=0$, and $\mu v_\ast=\nu u_\ast^\gamma$.
--
--   The result is conditional on a restart window of length $T>0$ starting at time $s$, where $0<s\le T/4$, $s<T/2$, and $s+T<H$. Assume that the trajectory started at $u(s,\cdot)$ has a conjugate mild solution representation on $[0,T]$ with the prescribed lower and upper density bounds $c$ and $M$ associated with $u_\ast$. This representation must agree with the classical restart trajectory. For a real tolerance $\delta$ assume $0\le\delta\le u_\ast/16$ and $4\delta\le 1$. Require $|u(s+\tau,x)-u_\ast|\le 4\delta$ for every elapsed time $\tau\in[0,T]$ and every $x\in[0,1]$.
--
--   For each mode index $n=0,1,\ldots$, let $\phi_n$ be the normalized Neumann cosine mode, with $\phi_0(x)=1$ and $\phi_n(x)=\sqrt{2}\cos(n\pi x)$ for $n\ge 1$. Write $\lambda_n=(n\pi)^2$ for its eigenvalue under the negative Neumann Laplacian, $w_n(t)$ for the cosine coefficient of $u(t,\cdot)-u_\ast$, and $S_n(t)$ for the cosine coefficient of the chemotactic and logistic terms in the cell density equation. Let $\sigma_n$ be the full linearized growth rate of mode $n$ about the equilibrium. The real residual coefficient is $R_n(t)=S_n(t)-(\lambda_n+\sigma_n)w_n(t)$.
--
--   For every elapsed time $r\in(T/2,T)$ the conclusions are
--
--   1. The residual coefficients, regarded as complex numbers, are square summable.
--
--   2. Their $\ell^2$ norm is bounded by the same constant $B$ for all such $r$.
--   $$
--   \sum_{n=0}^{\infty}|R_n(s+r)|^2<\infty,\qquad \left(\sum_{n=0}^{\infty}|R_n(s+r)|^2\right)^{1/2}\le B,\qquad B=2\sqrt{2}\bigl[|\chi_0|(C_{\mathrm{flux}}+|q_\ast|C_{\mathrm{sig}})+K_{\mathrm{log}}\bigr].
--   $$
--   Here $|\cdot|$ denotes absolute value or complex modulus. The factor $q_\ast=u_\ast^m(1+v_\ast)^{-\beta}$ is the equilibrium flux factor. The constant $C_{\mathrm{flux}}$ is the positive-time estimate constant for the derivative of the nonlinear chemotactic flux with density bounds $c,M$, window length $T$, and cutoff $T/2$. The constants $C_{\mathrm{sig}}$ and $K_{\mathrm{log}}$ are the uniform strong signal estimate constant at $u_\ast$ and the uniform logistic Taylor remainder constant at the equilibrium, respectively.
--
--   The estimate controls the entire modal residual left after removal of the full diagonalized linear growth. It is uniform on the open latter half of the restart window and does not assert the bound at either endpoint.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakWindowNonlinearL2.lean, lines 144-410, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_fc.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowNonlinearL2
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.weakRestartM_fullNonlinearRemainderCoeff_uniform_L2_of_solution
    {p : CM2Params} {uStar vStar T delta r H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hdeltaStar : delta ≤ uStar / 16)
    (hdeltaOne : 4 * delta ≤ 1)
    (hr : r ∈ Set.Ioo (T / 2) T) :
    Summable (fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v (D.a + r) n : ℝ) : ℂ)‖ ^ 2) ∧
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v (D.a + r) n : ℝ) : ℂ)) ≤
        paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq := by sorry
