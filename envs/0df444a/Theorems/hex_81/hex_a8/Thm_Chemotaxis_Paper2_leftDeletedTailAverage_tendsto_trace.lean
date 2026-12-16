-- Prove2me | Theorems.hex_81.hex_a8.Thm_Chemotaxis_Paper2_leftDeletedTailAverage_tendsto_trace
-- name    : Chemotaxis.Paper2.leftDeletedTailAverage_tendsto_trace
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:56.638739+00:00
-- url     : https://prove2.me/theorems/81a87dcf-cf11-52aa-adaa-529ff8360a8e
-- title:
--   Conditional left-hand trace limit for a terminal Duhamel average
-- statement:
--   Fix a time $t>0$ and a bound $M\ge 0$. Let $H$ be a real-valued function of real time $s$ and real spatial coordinate $y$. Assume that $H$ is jointly measurable and that, for every $s\in\mathbb R$, the function $H(s,\cdot)$ is continuous on $\mathbb R$ and integrable with respect to Lebesgue measure restricted to $[0,1]$. Assume that $|H(s,y)|\le M$ for all $s,y\in\mathbb R$ and that $H(s,\cdot)$ converges uniformly to $H(t,\cdot)$ on $[0,1]$ as $s\to t$ from either side. Write $S(\tau)$ for the full Neumann semigroup on the unit interval at elapsed time $\tau\ge 0$. Under these conditions, for every $x\in[0,1]$,
--
--   $$
--   \lim_{r\uparrow t}\frac{1}{t-r}\int_r^t \bigl[S(t-s)H(s,\cdot)\bigr](x)\,ds=H(t,x).
--   $$
--
--   Here $r<t$ is the moving lower time endpoint, $s$ is the integration time, and the square brackets denote evaluation of the evolved spatial function at $x$.
--
--   The limit identifies the pointwise contribution per unit time of the shrinking terminal interval immediately before the fixed observation time $t$, including at the spatial endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean, lines 358-483, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4d.hex_f9.Def_Chemotaxis_Paper2_IntervalFullDuhamelTimeDerivativeHolder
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

theorem Chemotaxis.Paper2.leftDeletedTailAverage_tendsto_trace
    {t CQ : ℝ} (ht : 0 < t) (hCQ : 0 ≤ CQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_time : TendstoUniformlyOn H (H t) (𝓝 t) (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun r : ℝ =>
        (∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r))
      (𝓝[<] t) (𝓝 (H t x)) := by sorry
