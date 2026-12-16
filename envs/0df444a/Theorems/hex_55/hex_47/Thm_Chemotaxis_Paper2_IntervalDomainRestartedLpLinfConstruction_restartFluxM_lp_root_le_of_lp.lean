-- Prove2me | Theorems.hex_55.hex_47.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_restartFluxM_lp_root_le_of_lp
-- name    : Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartFluxM_lp_root_le_of_lp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:59:59.248465+00:00
-- url     : https://prove2.me/theorems/554732d6-c9dd-5bb0-9d9b-8b82bbc82727
-- title:
--   Conditional uniform flux bound on a restarted time window
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the cell density and chemical concentration of a classical solution on $[0,1]$ up to time $T$. For every $0<t<T$, assume $u>0$ and $v\ge 0$ on the closed interval. In $0<x<1$, the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m v_x/(1+v)^\beta)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. The derivatives are classical, and $u_x=v_x=0$ at both endpoints. The real model parameters are the chemotactic coefficient $\chi_0$, the flux exponent $m>0$, the sensitivity exponent $\beta\ge 0$, the growth and damping coefficients $A,B\ge 0$, the damping exponent $\alpha>0$, the chemical degradation and production rates $\mu,\nu>0$, and the source exponent $\gamma>0$. The parameter set also includes a positive integer dimension parameter $N$, while the spatial domain here is fixed to the unit interval.
--
--   Choose a real restart time $a>0$ and window length $h\ge 0$ with $a+h<T$. The estimate is conditional on $m=1$, a real exponent $P>1$ with $\gamma\le P$, and a real constant $C$ satisfying $\int_0^1 u(\tau,z)^P\,dz\le C$ for every time $\tau$ with $0<\tau<T$, where $z$ is the spatial integration variable. At relative time $s\in[0,h]$ and spatial position $y\in[0,1]$, let $F(s,y)=u(a+s,y)v_y(a+s,y)/(1+v(a+s,y))^\beta$ be the restarted chemotactic flux without the coefficient $\chi_0$. For every such $s$,
--   $$
--   \left(\int_0^1 |F(s,y)|^P\,dy\right)^{1/P} \le 2\nu(C+1)(C+1)^{1/P}.
--   $$
--
--   This estimate converts a solution-wide bound on the $P$th moment of the cell density into a uniform spatial $L^P$ bound for the chemotactic flux over the restart window in the case $m=1$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainRestartedLpToSupBounds.lean, lines 25-142, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_24.hex_4d.Def_Chemotaxis_Paper2_IntervalDomainMRestartSources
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

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel

theorem Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartFluxM_lp_root_le_of_lp
    {p : CM2Params} {T a h s P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hm : p.m = 1) (hP : 1 < P) (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hs : s ∈ Icc (0 : ℝ) h) :
    (∫ y, ‖restartFluxM p a h u v s y‖ ^ P ∂ intervalMeasure 1) ^ (1 / P) ≤
      (2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P) := by sorry
