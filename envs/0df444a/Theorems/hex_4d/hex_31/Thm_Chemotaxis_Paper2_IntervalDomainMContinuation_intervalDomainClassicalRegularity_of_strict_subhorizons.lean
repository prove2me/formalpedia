-- Prove2me | Theorems.hex_4d.hex_31.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_intervalDomainClassicalRegularity_of_strict_subhorizons
-- name    : Chemotaxis.Paper2.IntervalDomainMContinuation.intervalDomainClassicalRegularity_of_strict_subhorizons
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:52.900337+00:00
-- url     : https://prove2.me/theorems/4d316294-0223-588f-adea-45cc5a5ca46f
-- title:
--   Conditional extension of classical regularity from strict subhorizons
-- statement:
--   Let $T>0$ be a real time horizon and let $u$ and $v$ be real-valued fields on $\mathbb R\times[0,1]$. Assume that the same pair has the following regularity on $(0,S)$ for every real $S$ with $0<S<T$. Then, conditional on this assumption, the pair has that regularity on $(0,T)$.
--
--   1. For every time $t\in(0,T)$, the spatial slices of both fields are twice continuously differentiable on the open interval.
--   $$
--   u(t,\cdot),\ v(t,\cdot)\in C^2((0,1)).
--   $$
--   2. For every spatial point $x\in[0,1]$, including both endpoints, the time slices of both fields are differentiable at every interior time and have continuous time derivatives on the open time interval.
--   $$
--   u(\cdot,x),\ v(\cdot,x)\in C^1((0,T)).
--   $$
--   Here $\cdot$ denotes the variable of the slice, and $C^k$ denotes continuous differentiability through order $k$. In the hypothesis the same two requirements are imposed with $S$ in place of $T$.
--
--   The result transfers the stated slice regularity to the entire open time interval without asserting regularity at the terminal time or imposing a boundary condition.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMBoundedReachability.lean, lines 26-171, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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

open Filter Topology Set
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainM intervalDomainClassicalRegularity)

theorem Chemotaxis.Paper2.IntervalDomainMContinuation.intervalDomainClassicalRegularity_of_strict_subhorizons
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (_hT : 0 < T)
    (hsub : ∀ S, 0 < S → S < T →
      intervalDomainClassicalRegularity S u v) :
    intervalDomainClassicalRegularity T u v := by sorry
