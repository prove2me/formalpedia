-- Prove2me | Theorems.hex_4a.hex_79.Thm_Chemotaxis_Paper2_conjugateMildM_timeSlice_continuousOn_Ioc
-- name    : Chemotaxis.Paper2.conjugateMildM_timeSlice_continuousOn_Ioc
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:35.753268+00:00
-- url     : https://prove2.me/theorems/4a79d444-1b03-52e7-b7f8-15aefc4b7459
-- title:
--   Conditional continuity in time at each spatial point
-- statement:
--   Let $I=[0,1]$ and let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the parameters of the general-$m$ chemotaxis model. Here $N$ is a positive integer, $\alpha,\gamma,m,\mu,\nu$ are positive reals, $a,b,\beta$ are nonnegative reals, and $\chi_0$ is an unrestricted real. Let $u$ be a real-valued trajectory in the conjugate Neumann heat-kernel mild formulation for this model on $I$, with initial datum $u_0$ and terminal time $T>0$. Assume joint measurability in time and space and continuity of each spatial slice for $0<t\leq T$. Assume also that there are real constants $M>0$ and $c>0$ such that $|u(t,y)|\leq M$ and $c\leq u(t,y)$ for every $0<t\leq T$ and $y\in I$. The result is conditional on the zero extension of $u_0$ being bounded in absolute value by $M$ on the real line and being almost everywhere strongly measurable with respect to Lebesgue measure restricted to $I$.
--
--   For each fixed $x\in I$, the function $t\mapsto u(t,x)$ is continuous on $(0,T]$. In terms of a time variable $s$ approaching a reference time $t$ within that set, this means
--
--   $$
--   \lim_{\substack{s\to t\\ s\in(0,T]}}u(s,x)=u(t,x)\qquad\text{for every }t\in(0,T].
--   $$
--
--   This is pointwise temporal continuity at positive times, including continuity from the left at $T$. It does not assert temporal continuity at the initial time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildTimeContinuity.lean, lines 312-650, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set intervalIntegral
open scoped Topology Interval
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_s_param_joint_measurable_prime
  logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalDuhamelIntegrability (valueDuhamel_sup_bound_universal valueDuhamel_intervalIntegrable_of_joint_measurable)
open Chemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.conjugateMildM_timeSlice_continuousOn_Ioc
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1))
    (x : intervalDomainPoint) :
    ContinuousOn (fun t : ℝ => D.u t x) (Set.Ioc (0 : ℝ) D.T) := by sorry
