-- Prove2me | Theorems.hex_97.hex_c5.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaDistance_restart_exponential_bound_of_small_generalM
-- name    : Chemotaxis.Paper3.intervalDomainX2SigmaDistance_restart_exponential_bound_of_small_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:15.804771+00:00
-- url     : https://prove2.me/theorems/97c54f27-99d0-5e6e-9039-f5ddcd356a17
-- title:
--   Conditional exponential decay after a small restart for a general chemotactic flux exponent
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a global classical solution on $[0,1]$. For every finite $T>0$, the solution is classical on the time window ending at $T$, with $u>0$ and $v\ge 0$ on the closed interval for $0<s<T$. In the interior $0<x<1$, the equations are $u_s=u_{xx}-\chi_0\partial_x(u^m(1+v)^{-\beta}v_x)+u(r-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote time or spatial derivatives. Both spatial derivatives $u_x$ and $v_x$ vanish at $x=0$ and $x=1$ for $0<s<T$. The parameter set includes a positive integer $N$, while the spatial domain here is the unit interval. The flux exponent $m$, logistic exponent $\alpha$, signal production exponent $\gamma$, signal degradation coefficient $\mu$, and signal production coefficient $\nu$ are positive. The logistic growth and damping coefficients $r$ and $b$ and the sensitivity exponent $\beta$ are nonnegative. The chemotactic sensitivity prefactor $\chi_0$ is real.
--
--   Let $u_*>0$ and $v_*\ge 0$ be spatially constant equilibrium values satisfying $u_*(r-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$. Assume a full linearized spectral gap $g>0$, meaning that the linearized growth rate of every Neumann cosine mode, including the constant mode, is at most $-g$. Fix a restart time $a>0$, a fractional order $3/4<\sigma<1$, and a radius $R>0$. For a density profile $w$, write $D_\sigma(w)$ for its spectral distance from $u_*$, given by the square root of the weighted cosine energy of $w-u_*$. The coefficient of mode $n=0,1,\ldots$ is squared in modulus and weighted by $(1+\lambda_n)^{2\sigma}$, where $\lambda_n=(n\pi)^2$ is the corresponding Neumann eigenvalue.
--
--   Let $R_0$ be the local positivity and endpoint trace radius at $u_*$, $P$ the power scaling factor for exponent $m$ at $u_*$, and $E$ the $C^1$ embedding bound for the fractional spectral space of order $\sigma$ on $[0,1]$. Require $R\le\min\{R_0,1/(PE)\}$. Let $Q$ be the full quadratic remainder constant at the equilibrium, evaluated with the uniform strong signal estimate and the uniform logistic Taylor estimate. The effective uniform quadratic bound is $K=(Q+1)PE^2$. The linear smoothing constant is $C=(\sigma/[e g/(2(g+H))])^\sigma$, with $H=1+|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|$ and $e$ the base of the natural exponential. Put $d=g/2-g/4$. Require $CKR^2d^{\sigma-1}\Gamma(1-\sigma)\le R/4$, where $\Gamma$ is the Euler gamma function and $d^{\sigma-1}\Gamma(1-\sigma)$ is the mass of the singular time kernel with exponential damping $d$. Finally, require $D_\sigma(u(a,\cdot))\le R/2$.
--
--   Under these additional assumptions, the conditional estimate holds for every elapsed time $\tau\ge 0$.
--   $$
--   D_\sigma\bigl(u(a+\tau,\cdot)\bigr)\le R\exp\bigl(-g\tau/4\bigr).
--   $$
--
--   The estimate converts small spectral distance at a positive restart time into an exponential bound for the population component at all subsequent times, with prefactor $R$ and decay rate $g/4$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongBootstrapGeneralM.lean, lines 56-207, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_38.hex_61.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainX2SigmaDistance_restart_exponential_bound_of_small_generalM
    {p : CM2Params} {sigma uStar vStar gap a radius : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (ha : 0 < a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hradius : 0 < radius)
    (hradiusPositivity :
      radius ≤ intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar)
    (hquadratic :
      (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq) * radius ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
        radius / 4)
    (hrestart :
      intervalDomainX2SigmaDistance sigma uStar (u a) ≤ radius / 2) :
    ∀ tau, 0 ≤ tau →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        radius * Real.exp (-(gap / 4) * tau) := by sorry
