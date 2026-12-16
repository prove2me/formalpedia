-- Prove2me | Theorems.hex_79.hex_11.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_log_gradient_bound
-- name    : Chemotaxis.Paper2.IntervalDomainM.elliptic_log_gradient_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.043264+00:00
-- url     : https://prove2.me/theorems/791138af-1cba-5377-9869-2b379464792b
-- title:
--   Pointwise relative gradient bound for the chemical concentration
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on the unit interval for $0<t<T$, where $t$ is time and $x\in[0,1]$ is position. Assume $u>0$ and $v\ge 0$ on the closed interval. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints for $0<t<T$. Subscripts and $\partial_x$ denote partial derivatives, with the spatial derivatives at the endpoints understood in the Neumann sense. The model includes a positive integer parameter $N$ that does not enter these interval equations. The reaction coefficients are $a,b\ge 0$, with $\alpha>0$ the damping exponent. The chemical decay and production coefficients are $\mu,\nu>0$, with $\gamma>0$ the production exponent. The density exponent in the chemotactic flux is $m>0$, the sensitivity exponent is $\beta\ge 0$, and the sensitivity amplitude is the real parameter $\chi_0$.
--
--   For every $t$ with $0<t<T$,
--   $$
--   |v_x(t,x)|\le \sqrt{\mu}\,v(t,x)\qquad\text{for every }x\in[0,1].
--   $$
--
--   The estimate controls the absolute spatial derivative by the concentration at the same point with coefficient $\sqrt{\mu}$. Its formulation does not require division by the concentration.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMWeightedGradient.lean, lines 155-276, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.elliptic_log_gradient_bound
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv (intervalDomainLift (v t)) x| ≤
        Real.sqrt p.μ * intervalDomainLift (v t) x := by sorry
