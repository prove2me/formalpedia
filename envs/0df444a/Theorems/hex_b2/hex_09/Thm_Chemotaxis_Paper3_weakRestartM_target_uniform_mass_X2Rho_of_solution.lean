-- Prove2me | Theorems.hex_b2.hex_09.Thm_Chemotaxis_Paper3_weakRestartM_target_uniform_mass_X2Rho_of_solution
-- name    : Chemotaxis.Paper3.weakRestartM_target_uniform_mass_X2Rho_of_solution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:33.870863+00:00
-- url     : https://prove2.me/theorems/b209a5ec-c1b0-5a6c-aa93-f87db20f5576
-- title:
--   Conditional fractional Neumann smoothing at fixed mass for general chemotactic mobility
-- statement:
--   Let $u(t,x)$ be the population density and $v(t,x)$ the chemical concentration on the closed unit interval $[0,1]$, where $t$ is time and $x$ is position. Let $p$ be the model parameter set. It contains a positive integer dimension parameter $N$, the mobility exponent $m>0$, the logistic exponent $\alpha>0$, the signal production exponent $\gamma>0$, the signal decay and production rates $\mu,\nu>0$, the real chemotactic coefficient $\chi_0$, the logistic rates $a,b\ge 0$, and the sensitivity exponent $\beta\ge 0$. Here $a=b=0$, so the logistic reaction $u(a-bu^\alpha)$ vanishes. Let $(u_*,v_*)$ be a constant equilibrium with $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$.
--
--   Assume that $(u,v)$ is a classical solution up to a horizon $H>0$. For every $0<t<H$, assume $u(t,x)>0$ and $v(t,x)\ge 0$ for every $x\in[0,1]$. In the interior $(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote partial differentiation. Both spatial derivatives $u_x$ and $v_x$ vanish at $x=0,1$. Assume also that $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$, where $dx$ denotes spatial integration.
--
--   Let $T$ be the restart duration and the target time in the original time coordinate. Assume there is a restart time $\tau$ with $0<\tau\le T/4$, $\tau<T/2$, and $\tau+T<H$. The trajectory $u(\tau+r,x)$, initialized by $u(\tau,\cdot)$, is assumed to be a mild solution for the general mobility exponent on the window $0\le r\le T$, where $r$ is elapsed time from the restart. It lies in the prescribed positive cone with fixed lower and upper bounds determined by $u_*$. For every $r\in[0,T]$ and every $x\in[0,1]$, assume $|u(\tau+r,x)-u_*|\le 4\delta$, with $0\le\delta\le u_*/16$ and $4\delta\le 1$. Let $g>0$ be a mass-constrained spectral gap, meaning that every nonconstant Neumann cosine mode of the linearization about $(u_*,v_*)$ has growth rate at most $-g$. Fix a fractional power $0<\rho<1$.
--
--   Write $w=u(T,\cdot)-u_*$ for the density perturbation at the target time. Let $X_2^\rho=D((I-\Delta_N)^\rho)$ be the domain in $L^2(0,1)$ of the fractional power of the identity $I$ minus the homogeneous Neumann Laplacian $\Delta_N$. For each nonnegative integer $n$, let $\widehat w_n$ be the coefficient of $w$ in the normalized Neumann cosine basis and $\lambda_n=(n\pi)^2$ the corresponding eigenvalue of $-\Delta_N$. The norm on this space is the square root of $\sum_{n=0}^{\infty}(1+\lambda_n)^{2\rho}|\widehat w_n|^2$. Under the stated conditions the conclusions are
--
--   1. The perturbation belongs to $X_2^\rho$, meaning that its weighted cosine energy is summable.
--   2. Its spectral norm satisfies
--
--   $$
--   \|w\|_{X_2^\rho}\le 1+2C(T/4)^{-\rho}+B K(C,\rho,g/2).
--   $$
--
--   Here $C$ is the strong smoothing constant of the unit-interval linearization for $p$, $(u_*,v_*)$, $g$, and $\rho$. The constant $B$ is the fixed general-mobility bound on the nonlinear remainder in the square-summable cosine coefficient norm for $p$, $(u_*,v_*)$, and the window duration $T$. The quantity $K(C,\rho,g/2)$ is the mass of the restarted positive-time smoothing kernel with smoothing constant $C$, fractional power $\rho$, and decay rate $g/2$.
--
--   The mathematical role of this conditional result is to convert uniform spatial closeness on a positive restart window into membership and a uniform bound in a fractional Neumann space at the original time $T$, using a gap only on the nonconstant modes under the equilibrium mass constraint.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMMinimalWeakSupBasinEntry.lean, lines 28-152, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_ae.hex_ed.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowStrongSmoothing
import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.weakRestartM_target_uniform_mass_X2Rho_of_solution
    {p : CM2Params} {uStar vStar T delta gap rho H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hdeltaStar : delta ≤ uStar / 16)
    (hdeltaOne : 4 * delta ≤ 1)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    IntervalDomainX2SigmaPerturbation rho uStar (u T) ∧
      intervalDomainX2SigmaDistance rho uStar (u T) ≤
        paper3WeakWindowStrongSmoothingBoundGeneralM
          p uStar vStar T gap rho heq := by sorry
