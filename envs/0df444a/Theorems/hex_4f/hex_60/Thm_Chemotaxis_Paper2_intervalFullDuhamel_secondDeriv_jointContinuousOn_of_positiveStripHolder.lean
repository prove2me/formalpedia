-- Prove2me | Theorems.hex_4f.hex_60.Thm_Chemotaxis_Paper2_intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
-- name    : Chemotaxis.Paper2.intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:41.61538+00:00
-- url     : https://prove2.me/theorems/4f60e97a-4671-56c6-a665-25bfcacceea5
-- title:
--   Conditional joint continuity of the integrated second Neumann heat derivative
-- statement:
--   Let $T>0$ be the upper time horizon and let $C_Q\in\mathbb R$ be a uniform bound. Let $F(s,y)$ be a jointly measurable real-valued function of real time $s$ and real spatial coordinate $y$. For every real $s$, the slice $F(s,\cdot)$ is continuous on $\mathbb R$ and Lebesgue integrable on $[0,1]$. Assume $|F(s,y)|\leq C_Q$ for all real $s$ and $y$. For every lower time cutoff $\tau>0$, assume there exist a Hölder exponent $0<\theta<1$ and a constant $H_Q\geq 0$, which may depend on $\tau$, such that $|F(s,p)-F(s,q)|\leq H_Q|p-q|^\theta$ for every real $s$ with $\tau\leq s\leq T$ and every $p,q\in(0,1)$. Write $S_r$ for the heat propagator on $[0,1]$ given by the full periodised-image kernel with homogeneous Neumann boundary conditions and integrated against the spatial slice with respect to Lebesgue measure.
--
--   Under these assumptions the map
--
--   $$
--   (t,x)\longmapsto\int_0^t [\partial_x^2 S_{t-s}F(s,\cdot)](x)\,ds
--   $$
--
--   is jointly continuous on $(0,T)\times[0,1]$ in the relative topology. Here $t$ is the evaluation time, $x$ is the spatial evaluation point, $r=t-s$ is the elapsed time, and $ds$ denotes Lebesgue integration in time. The operator $\partial_x^2$ is the iterated ordinary derivative of the kernel expression in its real spatial evaluation variable.
--
--   The precise role of the result is to establish joint time and space continuity of the integral of the second spatial kernel derivative, including at both spatial endpoints and only for evaluation times strictly between $0$ and $T$.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateMildJointTimeDerivativeInterior.lean, lines 695-876, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)

theorem Chemotaxis.Paper2.intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
    {T CQ : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ s, Continuous (F s))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ T →
          ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
            |F s p - F s q| ≤ HQ * |p - q| ^ theta) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) y) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by sorry
