-- Prove2me | Theorems.hex_da.hex_7c.Thm_Chemotaxis_Paper3_interval_holder_mass_lower_of_sSup_ge_half
-- name    : Chemotaxis.Paper3.interval_holder_mass_lower_of_sSup_ge_half
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:35.219461+00:00
-- url     : https://prove2.me/theorems/da7cbcb7-6b20-534d-abf3-7c629c86e455
-- title:
--   Lower bound for the integral of a nonnegative $1/2$-Hölder function on the unit interval from a lower bound on its supremum
-- statement:
--   Let $c>0$ and $G\ge 0$ be real constants and let $f:\mathbb R\to\mathbb R$ be a function with the following properties.
--
--   1. $f(x)\ge 0$ for every $x\in\mathbb R$.
--
--   2. $f$ is continuous on $[0,1]$.
--
--   3. $f$ is Hölder continuous of exponent $1/2$ on $[0,1]$ with constant $G$, that is, $|f(x)-f(y)|\le G\,|x-y|^{1/2}$ for all $x,y\in[0,1]$.
--
--   4. The supremum of $f$ over $[0,1]$ is at least $c/2$, that is, $\sup_{x\in[0,1]}f(x)\ge c/2$.
--
--   Then
--
--   $$
--   \frac{c}{4}\,\min\Bigl\{\frac12,\ \Bigl(\frac{c}{8\,(G+1)}\Bigr)^{2}\Bigr\}\le\int_0^1 f(x)\,dx .
--   $$
--
--   The result is a quantitative lower bound for the integral over $[0,1]$ of a nonnegative $1/2$-Hölder function whose supremum is at least $c/2$. The lower bound depends only on $c$ and on the Hölder constant $G$, so a large value of the supremum together with a bound on the Hölder constant forces a definite amount of mass.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMNegativeSensitivity.lean, lines 307-390, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Filter Set Topology MeasureTheory

theorem Chemotaxis.Paper3.interval_holder_mass_lower_of_sSup_ge_half
    {f : ℝ → ℝ} {c G : ℝ} (hc : 0 < c) (hG : 0 ≤ G)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ x, 0 ≤ f x)
    (hhol : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ G * |x - y| ^ ((1 : ℝ) / 2))
    (hsup : c / 2 ≤ sSup (f '' Set.Icc (0 : ℝ) 1)) :
    c * min (1 / 2 : ℝ) ((c / (8 * (G + 1))) ^ 2) / 4 ≤
      ∫ x in (0 : ℝ)..1, f x := by sorry
