-- Prove2me | Theorems.hex_cd.hex_08.Thm_Chemotaxis_Paper2_conjugateFixedOldHistory_hasDerivAt
-- name    : Chemotaxis.Paper2.conjugateFixedOldHistory_hasDerivAt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:37:19.666184+00:00
-- url     : https://prove2.me/theorems/cd0846ca-170a-5516-8d95-6973e9be886b
-- title:
--   Time differentiation of a fixed conjugate chemotaxis history
-- statement:
--   Let $a,t\in\mathbb R$ satisfy $0\leq a<t$, and let $C\geq 0$. Let $Q$ be a jointly measurable real-valued flux of real time $s$ and real spatial coordinate $y$. For every $s\in\mathbb R$, assume that $Q(s,\cdot)$ is continuous on $\mathbb R$ and Lebesgue integrable on $[0,1]$. Assume $|Q(s,y)|\leq C$ for all real $s,y$. No endpoint values are prescribed for $Q$.
--
--   Let $K_N(\tau,x,y)$ be the heat kernel on $[0,1]$ with homogeneous Neumann boundary conditions at both endpoints, where $\tau>0$ is the time lag, $x$ is the observation coordinate, and $y$ is the integration coordinate. For a variable observation time $r>a$ and a history time $s\in[0,a]$, set $G_{r,s}(x)=-\int_0^1\partial_y K_N(r-s,x,y)Q(s,y)\,dy$. For every $x\in[0,1]$, the fixed-history integral is differentiable in $r$ at $r=t$ and satisfies
--
--   $$
--   \left.\frac{d}{dr}\int_0^a G_{r,s}(x)\,ds\right|_{r=t}
--   =\int_0^a\partial_x^2G_{t,s}(x)\,ds.
--   $$
--
--   The result identifies the time derivative of the history ending at the fixed cutoff $a$ with the integral of the second spatial derivative. The time lags at $r=t$ are bounded below by $t-a>0$, and the identity includes both spatial endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateSemigroupTimeDerivative.lean, lines 156-292, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_42.Def_Chemotaxis_Paper2_IntervalConjugateSemigroupTimeDerivative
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
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)

theorem Chemotaxis.Paper2.conjugateFixedOldHistory_hasDerivAt
    {a t CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t) (hCQ : 0 ≤ CQ)
    {Q : ℝ → ℝ → ℝ}
    (hQmeas : Measurable (Function.uncurry Q))
    (hQcont : ∀ s, Continuous (Q s))
    (hQint : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQbound : ∀ s y, |Q s y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => ∫ s in (0 : ℝ)..a,
        conjugateOldValueIntegrand Q r s x)
      (∫ s in (0 : ℝ)..a, conjugateOldHessIntegrand Q t s x)
      t := by sorry
