-- Prove2me | Theorems.hex_6d.hex_81.Thm_Chemotaxis_Paper2_intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder
-- name    : Chemotaxis.Paper2.intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:47.434928+00:00
-- url     : https://prove2.me/theorems/6d81871d-bda3-556d-b5fb-b9f89c2bb349
-- title:
--   Conditional time differentiation of the Neumann Duhamel term with a uniform terminal trace
-- statement:
--   Fix a time $t>0$, a Hölder exponent $0<\theta<1$, and constants $C_Q\geq 0$ and $H_Q\geq 0$. Let $H(s,y)$ be a jointly measurable real-valued function of real time $s$ and real spatial coordinate $y$. For every real $s$, the slice $H(s,\cdot)$ is continuous on $\mathbb R$ and Lebesgue integrable on $[0,1]$. Assume $|H(s,y)|\leq C_Q$ for all real $s$ and $y$, and assume that $H(s,\cdot)$ converges uniformly on $[0,1]$ to $H(t,\cdot)$ as $s$ tends to $t$ from either side. For every $s$ with $t/2<s<t$ and every $a,b\in(0,1)$, assume $|H(s,a)-H(s,b)|\leq H_Q|a-b|^\theta$, with the same Hölder bound $H_Q$ for all such $s$. Write $S_r$ for the heat propagator on $[0,1]$ given by the full periodised-image kernel with homogeneous Neumann boundary conditions and integrated against the spatial slice with respect to Lebesgue measure.
--
--   Under these assumptions, for each fixed $x\in[0,1]$, the Duhamel integral with variable upper time $\tau$ has an ordinary time derivative at $\tau=t$ given by
--
--   $$
--   \left.\frac{d}{d\tau}\left(\int_0^\tau [S_{\tau-s}H(s,\cdot)](x)\,ds\right)\right|_{\tau=t}
--   =\int_0^t [\partial_x^2 S_{t-s}H(s,\cdot)](x)\,ds+H(t,x).
--   $$
--
--   Here $r=\tau-s$ is the elapsed time in the variable-time integral, $ds$ denotes Lebesgue integration in time, and $\partial_x^2$ is the iterated ordinary derivative of the kernel expression in its real spatial evaluation variable, evaluated at $x$ even when $x$ is an endpoint. The precise role of the formula is to separate the time derivative into the integrated second spatial derivative of the propagated source and the terminal source value contributed by the moving upper limit.
-- source:
--   Chemotaxis/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean, lines 965-1229, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)

theorem Chemotaxis.Paper2.intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder
    {t theta CQ HQ : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_time : TendstoUniformlyOn H (H t) (𝓝 t) (Set.Icc (0 : ℝ) 1))
    (hH_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |H s a - H s b| ≤ HQ * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s) (H s) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (H s) z) y) x) +
        H t x) t := by sorry
