-- Prove2me | Theorems.hex_b5.hex_e2.Thm_Chemotaxis_Paper2_IntervalDomainM_slow_cross_finite_descent_closed_uniform
-- name    : Chemotaxis.Paper2.IntervalDomainM.slow_cross_finite_descent_closed_uniform
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:11.955669+00:00
-- url     : https://prove2.me/theorems/b5e20939-5365-54f2-9f10-833a8c96ad15
-- title:
--   Conditional finite-step estimate for the signed chemotactic term
-- statement:
--   Let $T>0$ be a real time horizon, and let $u$ and $v$ be a classical population density and chemical concentration on the unit interval $[0,1]$ for $0<t<T$. Assume $u(t,x)>0$ and $v(t,x)\ge 0$ for every such $t$ and every $x\in[0,1]$. For $x\in(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m v_x/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both $u_x$ and $v_x$ vanish at $x=0$ and $x=1$ for every $0<t<T$. Subscripts denote partial derivatives in time $t$ or position $x$. The real coefficient $\chi_0$ sets the chemotactic strength and has no sign restriction. The exponents $\alpha>0$ and $\gamma>0$ govern population damping and chemical production, respectively. The rates $\mu>0$ and $\nu>0$ govern chemical decay and production, while $a\ge 0$ and $b\ge 0$ are the population growth and damping coefficients. The parameter set also includes a positive integer $N$ that does not enter the equations or the estimate. For this conditional estimate, assume the density exponent satisfies $0<m<1$ and the sensitivity exponent satisfies $\beta\ge 1$. Let $k$ be a nonnegative integer counting the descent steps, and set the real energy exponent to $q=2^{k+1}(1-m)>1$.
--
--   Let $A$ and $B$ be the accumulated and terminal coefficients of the $k$-step descent, respectively, as determined by the model parameters, $q$, and $k$. Write $C=A+\mu B$ for the combined coefficient. All spatial integrals below are evaluated at the indicated time.
--
--   1. The combined coefficient satisfies $C\ge 0$.
--   2. For every real $t$ with $0<t<T$,
--   $$
--   \chi_0(q-1)\int_0^1 \frac{u(t,x)^{q+m-2}u_x(t,x)v_x(t,x)}{(1+v(t,x))^\beta}\,dx
--   \le \frac{(k+1)(q-1)}{k+2}\int_0^1 u(t,x)^{q-2}|u_x(t,x)|^2\,dx
--   +C\left(\int_0^1 u(t,x)^q\,dx+1\right).
--   $$
--
--   The estimate gives a time-uniform upper bound on the signed chemotactic contribution to the $L^q$ energy balance in terms of the weighted diffusion integral and the density moment plus one. It does not bound the absolute value of the chemotactic contribution.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMSlowLpBound.lean, lines 134-301, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_52.hex_bb.Def_Chemotaxis_Paper2_IntervalDomainMSlowLpBound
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

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem Chemotaxis.Paper2.IntervalDomainM.slow_cross_finite_descent_closed_uniform
    {p : CM2Params} {T pExp : ℝ} {steps : ℕ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1)
    (hpdef : pExp = (2 : ℝ) ^ (steps + 1) * (1 - p.m))
    (hp : 1 < pExp) :
    0 ≤ slowDescentClosedCoeff p pExp steps ∧
      ∀ t, 0 < t → t < T →
        p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
          ((steps : ℝ) + 1) * ((pExp - 1) / ((steps : ℝ) + 2)) *
            (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (pExp - 2) *
                |deriv (intervalDomainLift (u t)) x| ^ 2) +
          slowDescentClosedCoeff p pExp steps *
            ((∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ pExp) + 1) := by sorry
