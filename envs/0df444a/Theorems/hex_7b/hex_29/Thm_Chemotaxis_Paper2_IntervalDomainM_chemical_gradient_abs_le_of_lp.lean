-- Prove2me | Theorems.hex_7b.hex_29.Thm_Chemotaxis_Paper2_IntervalDomainM_chemical_gradient_abs_le_of_lp
-- name    : Chemotaxis.Paper2.IntervalDomainM.chemical_gradient_abs_le_of_lp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:33.667093+00:00
-- url     : https://prove2.me/theorems/7b299831-93f2-5282-a692-150e71d5a165
-- title:
--   Conditional pointwise bound for the chemical gradient from a density moment
-- statement:
--   Let $u$ and $v$ be the cell density and chemical concentration of a classical solution on $[0,1]$ up to time $T>0$, with $u>0$ and $v\ge 0$ on the closed interval for all $0<t<T$. The interior equations are $u_t=u_{xx}-\chi_0\partial_x(u^m v_x/(1+v)^\beta)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both fields have zero normal derivative at the endpoints. Subscripts denote partial derivatives in time $t$ or position $x$. The parameters are the flux exponent $m>0$, the sensitivity exponent $\beta\ge 0$, the real chemotactic coefficient $\chi_0$, the logistic coefficients $A,B\ge 0$, the logistic exponent $\alpha>0$, the chemical decay rate $\mu>0$, the production coefficient $\nu>0$, and the production exponent $\gamma>0$.
--
--   Fix a time $0<t<T$ and a point $x\in[0,1]$. The estimate is conditional on a real exponent $P\ge\gamma$ and a real bound $C$ such that $\int_0^1 u(t,z)^P\,dz\le C$, where $z$ is the spatial integration variable and the integral is with respect to Lebesgue measure. Write $\widetilde v_t$ for the extension of the spatial profile $v(t,\cdot)$ by zero to the real line. In the formula the prime denotes its spatial derivative, with value zero assigned wherever the ordinary derivative does not exist.
--
--   $$
--   |\widetilde v_t'(x)|\le 2\nu(C+1).
--   $$
--
--   This is a pointwise estimate at a fixed time. It controls the chemical gradient on the interval using only a density moment at that same time and does not require a time-uniform moment bound.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMSlowLinfBound.lean, lines 393-503, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.chemical_gradient_abs_le_of_lp
    {p : CM2Params} {T t pExp C x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ Icc (0 : ℝ) 1)
    (hγp : p.γ ≤ pExp)
    (hpower : intervalDomainM.integral (fun z => (u t z) ^ pExp) ≤ C) :
    |deriv (intervalDomainLift (v t)) x| ≤ 2 * p.ν * (C + 1) := by sorry
