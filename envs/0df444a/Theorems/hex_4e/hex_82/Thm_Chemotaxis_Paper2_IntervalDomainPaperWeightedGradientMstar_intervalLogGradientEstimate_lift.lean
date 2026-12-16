-- Prove2me | Theorems.hex_4e.hex_82.Thm_Chemotaxis_Paper2_IntervalDomainPaperWeightedGradientMstar_intervalLogGradientEstimate_lift
-- name    : Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar.intervalLogGradientEstimate_lift
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:41.925995+00:00
-- url     : https://prove2.me/theorems/4e82486c-d542-58df-9b40-6bc27ca98f1b
-- title:
--   Two weighted chemical-gradient estimates on the unit interval
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the cell density and chemical concentration of a classical solution on $[0,1]$ up to time $T$. For every $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\ge 0$ throughout $[0,1]$. In the interior $0<x<1$, the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m v_x/(1+v)^\eta)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. The derivatives are classical, and $u_x=v_x=0$ at both endpoints for every $0<t<T$. Subscripts denote partial derivatives. The real model parameters are the chemotactic coefficient $\chi_0$, the flux exponent $m>0$, the sensitivity exponent $\eta\ge 0$, the growth and damping coefficients $A,B\ge 0$, the damping exponent $\alpha>0$, the chemical degradation and production rates $\mu,\nu>0$, and the source exponent $\gamma>0$. The parameter set also includes a positive integer dimension parameter $N$, while the spatial domain here is fixed to the unit interval.
--
--   Fix real exponents $q>1$ and $\beta\ge 0$, where $\beta$ is the estimate's weight parameter and need not equal $\eta$. Let $Y_q$ denote the elliptic-source Young constant for the fixed model parameters and exponent $q$. Set $M_q=\mu^q(2Y_q/\mu)$ and $\Theta(\beta)=\beta^\beta(1+\beta)^{-(1+\beta)}$. Write $U$ and $V$ for the extensions of $u$ and $v$ by zero outside $[0,1]$, with $V_x$ denoting the derivative in the spatial variable $x$. For every $t$ with $0<t<T$, both estimates hold.
--
--   1. The chemical concentration gives the denominator in the first weight.
--   $$
--   \int_0^1 \frac{|V_x(t,x)|^{2q}}{V(t,x)^q}\,dx \le M_q\int_0^1 U(t,x)^{\gamma q}\,dx.
--   $$
--
--   2. The shifted concentration gives the denominator in the second weight.
--   $$
--   \int_0^1 \frac{|V_x(t,x)|^{2q}}{(1+V(t,x))^{(1+\beta)q}}\,dx \le \Theta(\beta)^q M_q\int_0^1 U(t,x)^{\gamma q}\,dx.
--   $$
--
--   The two estimates control distinct weighted integrals of the chemical gradient by the same spatial moment of the cell density at the same time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainPaperWeightedGradientMstar.lean, lines 230-367, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_9a.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainPaperWeightedGradientMstar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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
open Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2

theorem Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar.intervalLogGradientEstimate_lift
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
          |deriv (intervalDomainLift (v t)) x| ^ (2 * q) /
            intervalDomainLift (v t) x ^ q) ≤
        intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (p.γ * q)) ∧
      (∫ x in (0 : ℝ)..1,
          |deriv (intervalDomainLift (v t)) x| ^ (2 * q) /
            (1 + intervalDomainLift (v t) x) ^ ((1 + beta) * q)) ≤
        (Theta_beta beta) ^ q * intervalLogGradientMstar p q *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (p.γ * q)) := by sorry
