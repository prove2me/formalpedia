-- Prove2me | Theorems.hex_6d.hex_ba.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classicalSolution_overlap_unique
-- name    : Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classicalSolution_overlap_unique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:52.922226+00:00
-- url     : https://prove2.me/theorems/6dba4036-1c6f-56f9-951a-2b6602f9dfd0
-- title:
--   Conditional uniqueness of both fields on the common time interval
-- statement:
--   For each $i\in\{1,2\}$, let $T_i>0$ be a time horizon and let $(u_i,v_i)$ be a classical parabolic–elliptic solution on $[0,1]$ for $0<t<T_i$, with population density $u_i(t,x)>0$ and chemical concentration $v_i(t,x)\ge 0$ at every position $x\in[0,1]$. Both fields have zero outward normal derivative at both endpoints. In the interior $0<x<1$ each pair satisfies $\partial_t u_i=\partial_{xx}u_i-\chi_0\partial_x\bigl(u_i^m(1+v_i)^{-\beta}\partial_x v_i\bigr)+u_i(a-bu_i^\alpha)$ and $0=\partial_{xx}v_i-\mu v_i+\nu u_i^\gamma$, where $\partial_t$ denotes time differentiation and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. The parameters are common to the two solutions. The real coefficient $\chi_0$ scales chemotaxis, $m>0$ is the density exponent in the flux, and $\beta\ge 0$ is the sensitivity exponent. The constants $a,b\ge 0$ are the growth and damping coefficients, and $\alpha>0$ is the damping exponent. The constants $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The common parameter set also includes a positive integer $N$ that does not enter the equations on the interval.
--
--   Uniqueness is conditional on a common initial density $u_0$ that is continuous and bounded in absolute value on $[0,1]$ and has a uniform lower bound $\eta>0$ there. For each $i$ and every tolerance $\varepsilon>0$, assume there is a time radius $\delta>0$ such that $\sup_{x\in[0,1]}|u_i(t,x)-u_0(x)|<\varepsilon$ for every $0<t<\delta$. Then for every $0<t<\min\{T_1,T_2\}$ and every $x\in[0,1]$, the two conclusions are
--   $$
--   \begin{aligned}
--   \text{1.}\quad &u_1(t,x)=u_2(t,x),\\
--   \text{2.}\quad &v_1(t,x)=v_2(t,x).
--   \end{aligned}
--   $$
--
--   The result establishes pointwise uniqueness of the full solution pair throughout the common positive-time interval from a shared uniform initial trace of the population density alone.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMClassicalInitialOverlap.lean, lines 596-771, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classicalSolution_overlap_unique
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (htr₁ : InitialTrace intervalDomainM u₀ u₁)
    (htr₂ : InitialTrace intervalDomainM u₀ u₂) :
    ∀ t, 0 < t → t < min T₁ T₂ →
      ∀ x : intervalDomainPoint, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := by sorry
