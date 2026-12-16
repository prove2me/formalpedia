-- Prove2me | Theorems.hex_5b.hex_00.Thm_Chemotaxis_IntervalSemigroupHolderFamilyApprox_intervalFullSemigroup_eventually_uniform_family_of_holder
-- name    : Chemotaxis.IntervalSemigroupHolderFamilyApprox.intervalFullSemigroup_eventually_uniform_family_of_holder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:40.370439+00:00
-- url     : https://prove2.me/theorems/5b004867-48ef-52c1-bfc1-9394538338c4
-- title:
--   Conditional uniform approximation for a family with a common Hölder bound
-- statement:
--   Let $I$ be an arbitrary index set and let $f_i$ be a real-valued function on $\mathbb R$ for each $i\in I$. Assume each $f_i$ is continuous on $[0,1]$ and that a common real constant $G$ satisfies $|f_i(y)-f_i(x)|\le G\sqrt{|y-x|}$ for every $i\in I$ and every $x,y\in[0,1]$. Let $H_t$ denote the full periodised image heat propagator on $[0,1]$ with homogeneous Neumann boundary conditions at both endpoints. For every error tolerance $\varepsilon>0$, there is a time cutoff $\delta>0$ such that for every $t$ with $0<t<\delta$, every $i\in I$ and every $x\in[0,1]$,
--
--   $$
--   \bigl|(H_t f_i)(x)-f_i(x)\bigr|<\varepsilon.
--   $$
--
--   The common Hölder bound yields a single positive-time cutoff for the entire family and the entire closed interval.
-- source:
--   Chemotaxis/PDE/Interval/IntervalSemigroupHolderFamilyApprox.lean, lines 21-217, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.HeineCantor

set_option maxSynthPendingDepth 3

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis
open scoped Real

theorem Chemotaxis.IntervalSemigroupHolderFamilyApprox.intervalFullSemigroup_eventually_uniform_family_of_holder
    {ι : Type*} (f : ι → ℝ → ℝ) (G : ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Set.Icc (0 : ℝ) 1))
    (hholder : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, y ∈ Set.Icc (0 : ℝ) 1 →
        |f i y - f i x| ≤ G * Real.sqrt |y - x|) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 →
        dist (intervalFullSemigroupOperator t (f i) x) (f i x) < ε := by sorry
