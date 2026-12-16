-- Prove2me | Theorems.hex_a4.hex_ef.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classical_initial_u_unique_on_short
-- name    : Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classical_initial_u_unique_on_short
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.233082+00:00
-- url     : https://prove2.me/theorems/a4efa724-ca3d-5f15-a23c-5d6cf79bbfb2
-- title:
--   Conditional short-time uniqueness of the population density
-- statement:
--   For each $i\in\{1,2\}$, let $T_i>0$ be a time horizon and let $(u_i,v_i)$ be a classical parabolic–elliptic solution on $[0,1]$ for $0<t<T_i$. The population density $u_i(t,x)$ is strictly positive and the chemical concentration $v_i(t,x)$ is nonnegative for every $x\in[0,1]$ at those times. Both fields have zero outward normal derivative at $x=0$ and $x=1$. At interior positions $0<x<1$ they satisfy $\partial_t u_i=\partial_{xx}u_i-\chi_0\partial_x\bigl(u_i^m(1+v_i)^{-\beta}\partial_x v_i\bigr)+u_i(a-bu_i^\alpha)$ and $0=\partial_{xx}v_i-\mu v_i+\nu u_i^\gamma$. Here $t$ is time, $x$ is position, $\partial_t$ denotes time differentiation, and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. The real coefficient $\chi_0$ scales chemotaxis, $m>0$ is the density exponent in the flux, and $\beta\ge 0$ is the sensitivity exponent. The constants $a,b\ge 0$ are the growth and damping coefficients, and $\alpha>0$ is the damping exponent. The constants $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. Both solutions share these parameters and a positive integer parameter $N$ that does not enter the equations on the interval.
--
--   The conclusion is conditional on a common initial density $u_0$ that is continuous and bounded in absolute value on $[0,1]$ and satisfies $u_0(x)\ge\eta$ for some $\eta>0$ and every $x\in[0,1]$. For each $i$ and every tolerance $\varepsilon>0$, assume there is a time radius $\delta>0$ such that $\sup_{x\in[0,1]}|u_i(t,x)-u_0(x)|<\varepsilon$ for every $0<t<\delta$. Then there exists a positive real time horizon $H$ such that
--   $$
--   u_1(t,x)=u_2(t,x)\qquad\text{for every }0<t<H\text{ and every }x\in[0,1].
--   $$
--
--   The result gives agreement of the population densities on a single initial positive-time interval uniformly over the closed spatial domain. It states no equality of the chemical concentrations and makes no assertion of agreement throughout the full overlap.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMClassicalInitialOverlap.lean, lines 301-523, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classical_initial_u_unique_on_short
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (htr₁ : InitialTrace intervalDomainM u₀ u₁)
    (htr₂ : InitialTrace intervalDomainM u₀ u₂) :
    ∃ H > 0, ∀ t, 0 < t → t < H →
      ∀ x : intervalDomainPoint, u₁ t x = u₂ t x := by sorry
