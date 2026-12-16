-- Prove2me | Theorems.hex_7a.hex_94.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13StrongLogisticConstruction_weighted_gradient_moment_absorb
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction.weighted_gradient_moment_absorb
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:05:07.570351+00:00
-- url     : https://prove2.me/theorems/7a94580c-0095-548f-9798-e235b05f3b25
-- title:
--   Conditional absorption of a weighted chemical gradient moment on the unit interval
-- statement:
--   Let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta_0)$ be the model parameter tuple. The dimension parameter $N$ is a positive integer, and the remaining parameters are real. The logistic exponent $\alpha$, chemical production exponent $\gamma$, cell density exponent $m$ in the chemotactic flux, chemical decay rate $\mu$, and chemical production coefficient $\nu$ are positive. The cell growth coefficient $a$, logistic damping coefficient $b$, and sensitivity exponent $\beta_0$ are nonnegative. The chemotactic coefficient $\chi_0$ has no sign restriction. The spatial domain is $[0,1]$.
--
--   Let $T>0$ be real, and let the cell density $u$ and chemical concentration $v$ be real-valued functions of time $t$ and position $x$ on $\mathbb R\times[0,1]$. On $0<t<T$ they have the classical regularity required for the time derivative, spatial derivatives, and boundary conditions below. At each such time, $u(t,x)>0$ and $v(t,x)\ge 0$ for all $x\in[0,1]$. For $0<x<1$ they satisfy the parabolic–elliptic system
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_{xx}u-\chi_0\partial_x\!\left(u^m(1+v)^{-\beta_0}\partial_xv\right)+u(a-bu^\alpha),\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Here $\partial_t$ is the time derivative, $\partial_x$ is the spatial derivative, and $\partial_{xx}$ is the second spatial derivative. At both endpoints the outward normal derivatives of $u$ and $v$ vanish for every $0<t<T$.
--
--   The conclusions are conditional on real moment exponents $0<r<s$, a real weight exponent $\eta\ge 0$ distinct in role from $\beta_0$, a real absorption tolerance $\varepsilon>0$, and $\gamma q<s$ for $q=s/(s-r)$. Set $e=\varepsilon/2$, $d=(es/r)^{r/s}$, and $A=1/(qd^q)$. With $W(\eta)$ the weight factor for $\eta$ and $G(p,q)$ the unit interval weighted-gradient constant at exponent $q$, set $B=A W(\eta)^qG(p,q)$ and $k=s/(s-\gamma q)$. The fixed parameter-dependent remainder is $C=\bigl(B/(es/(\gamma q))^{\gamma q/s}\bigr)^k/k$. Write $U(t,x)$ and $V(t,x)$ for the extensions of $u(t,\cdot)$ and $v(t,\cdot)$ by zero outside $[0,1]$. The spatial derivative in the integral is taken on the interior, since the endpoints have zero Lebesgue measure.
--
--   1. The remainder satisfies $C\ge 0$.
--   2. For every real $t$ with $0<t<T$, the following inequality holds with respect to Lebesgue measure $dx$.
--   $$
--   \int_0^1 U(t,x)^r\,\frac{|\partial_x V(t,x)|^2}{(1+V(t,x))^{1+\eta}}\,dx
--   \le \varepsilon\int_0^1 U(t,x)^s\,dx+C.
--   $$
--
--   This estimate bounds the mixed density and chemical gradient moment by the prescribed multiple of the higher density moment plus a remainder independent of the solution and of the evaluation time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13LogisticPowerBounds.lean, lines 241-397, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_12.hex_83.Def_Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2

theorem Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction.weighted_gradient_moment_absorb
    {p : CM2Params} {T r s beta eps : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbeta : 0 ≤ beta) (hr : 0 < r) (hrs : r < s)
    (hgamma : p.γ * (s / (s - r)) < s) (heps : 0 < eps) :
    0 ≤ weightedGradientMomentAbsorbConstant p r s beta eps ∧
      ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ r *
          (|deriv (intervalDomainLift (v t)) x| ^ 2 /
            (1 + intervalDomainLift (v t) x) ^ (1 + beta))) ≤
        eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ s) +
            weightedGradientMomentAbsorbConstant p r s beta eps := by sorry
