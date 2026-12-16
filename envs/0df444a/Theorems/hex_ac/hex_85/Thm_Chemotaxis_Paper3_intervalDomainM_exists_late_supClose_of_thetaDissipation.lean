-- Prove2me | Theorems.hex_ac.hex_85.Thm_Chemotaxis_Paper3_intervalDomainM_exists_late_supClose_of_thetaDissipation
-- name    : Chemotaxis.Paper3.intervalDomainM_exists_late_supClose_of_thetaDissipation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:48.583033+00:00
-- url     : https://prove2.me/theorems/ac856712-401d-5f3a-9b30-4f470886c21a
-- title:
--   Conditional late-time uniform approximation from small logistic dissipation
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a global classical solution on $[0,1]$. At all positive times $t$, the equations on $(0,1)$ are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints. Subscripts denote partial derivatives in time $t$ or space $x$. Assume that $u$ is uniformly bounded over positive times and the closed interval and that $u(t,x)>0$ for every $t>0$ and $x\in(0,1)$. Here $m>0$ is the density exponent in the chemotactic flux, $\chi_0\in\mathbb R$ is the chemotactic coefficient, and $\beta\ge 0$ is the signal attenuation exponent. The coefficients $a,b\ge 0$ govern growth and logistic damping, $\alpha>0$ is the logistic exponent, $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent.
--
--   Fix a reference density $u_*>0$. The conclusion is conditional on the following assumption. For every positive time threshold $S$ and every positive dissipation tolerance $q$, there is a time $t\ge S$ at which the spatial integral $\int_0^1 (u(t,x)-u_*)\bigl(u(t,x)^\alpha-u_*^\alpha\bigr)\,dx$ is strictly less than $q$. Then
--   $$
--   \forall T\in\mathbb R\quad \forall\varepsilon>0\quad \exists t\ge T\quad
--   \sup_{x\in[0,1]}|u(t,x)-u_*|<\varepsilon.
--   $$
--   Here $T$ is the prescribed lower time threshold, $\varepsilon$ is the uniform error tolerance, and the supremum is taken over the entire closed interval.
--
--   The result turns arbitrarily small logistic dissipation at arbitrarily late times into uniform proximity to $u_*$ at arbitrarily late times. It does not assert uniform proximity at every sufficiently late time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyBasinEntry.lean, lines 106-253, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_exists_late_supClose_of_thetaDissipation
    (p : CM2Params) {uStar : ℝ}
    (huStar : 0 < uStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hlateTheta : ∀ T q : ℝ, 0 < T → 0 < q → ∃ t, T ≤ t ∧
      chemotaxisThetaDissipation intervalDomain uStar p.α (u t) < q)
    (T : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∃ t, T ≤ t ∧ SupCloseToConstant intervalDomainM (u t) uStar eps := by sorry
