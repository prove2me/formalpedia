-- Prove2me | Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge
-- name    : Chemotaxis.Paper3.interval_elliptic_lower_bound_of_source_ge
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:34.435915+00:00
-- url     : https://prove2.me/theorems/5f349ee0-cfc3-5d93-ba36-ba381946deaf
-- title:
--   Conditional Neumann elliptic lower bound from a uniform source bound
-- statement:
--   Let $V$ and $S$ be real-valued functions of a real spatial variable, with $V$ the elliptic profile and $S$ the source. Let $\mu>0$ be the zeroth-order coefficient and let $c_0$ be a real source lower bound, not necessarily positive. Assume that $V$ is continuous on $[0,1]$ and that its first derivative $V'$ is differentiable at every $y\in(0,1)$. For every such $y$, assume $V''(y)=\mu V(y)-S(y)$ and $S(y)\ge c_0$. Impose homogeneous Neumann conditions in the one-sided limiting sense $\lim_{y\downarrow0}V'(y)=0$ and $\lim_{y\uparrow1}V'(y)=0$. Conditional on these hypotheses,
--
--   $$
--   V(x)\ge \frac{c_0}{\mu}\qquad\text{for every }x\in[0,1].
--   $$
--
--   The comparison transfers a lower bound for the interior source to a pointwise lower bound for the elliptic profile on the entire closed interval.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceElliptic.lean, lines 82-230, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Filter Topology

theorem Chemotaxis.Paper3.interval_elliptic_lower_bound_of_source_ge
    {V Src : ℝ → ℝ} {mu c0 : ℝ} (hmu : 0 < mu)
    (hcont : ContinuousOn V (Set.Icc (0 : ℝ) 1))
    (hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv V) y)
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv V) y = mu * V y - Src y)
    (hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, c0 ≤ Src y)
    (hNeu0 : Filter.Tendsto (deriv V) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hNeu1 : Filter.Tendsto (deriv V) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, c0 / mu ≤ V x := by sorry
