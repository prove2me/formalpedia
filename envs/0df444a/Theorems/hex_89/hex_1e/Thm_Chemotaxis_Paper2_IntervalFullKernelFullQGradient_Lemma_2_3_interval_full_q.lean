-- Prove2me | Theorems.hex_89.hex_1e.Thm_Chemotaxis_Paper2_IntervalFullKernelFullQGradient_Lemma_2_3_interval_full_q
-- name    : Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:37:20.815917+00:00
-- url     : https://prove2.me/theorems/891eb20c-3e63-575c-a48d-36fab7f2fb5b
-- title:
--   Uniform $L^q$ estimate for the shifted Neumann heat divergence operator on the unit interval
-- statement:
--   Let $I=[0,1]$ carry Lebesgue measure, and let $K_N(t,x,y)$ be the full heat kernel for $\partial_t u=\partial_x^2u$ on $I$ with homogeneous Neumann boundary conditions $\partial_xu(t,0)=\partial_xu(t,1)=0$. Here $t>0$ is time, $x\in I$ is the observation point and $y\in I$ is the integration variable. For each real shift $\omega$, define the operator $T_\omega(t)$ by
--   $$
--   (T_\omega(t)f)(x)=-e^{-\omega t}\int_0^1\partial_y K_N(t,x,y)f(y)\,dy,
--   $$
--   where $\partial_y$ denotes differentiation in the kernel's second spatial variable. For each $\omega\in\mathbb R$ there exists a constant $C>0$ such that for every real exponent $q>1$, every $t>0$ and every real-valued measurable function $f$ on $I$ with finite $L^q(I)$ norm,
--   $$
--   \|T_\omega(t)f\|_{L^q(I)}\le C\bigl(1+t^{-1/2}\bigr)e^{-\omega t}\|f\|_{L^q(I)}.
--   $$
--   The norm is taken with respect to Lebesgue measure on $I$. The constant $C$ may depend on $\omega$ but is independent of $q$, $t$ and $f$. No boundary condition is imposed on $f$.
--
--   This estimate controls the shifted Neumann heat response to a divergence-form chemotactic flux in the same $L^q$ space as the flux. It gives a short-time bound of order $t^{-1/2}$ and retains the factor $e^{-\omega t}$ associated with the shift.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Lemma 2.3, PDF p. 14.
-- source:
--   Chemotaxis/Paper2/IntervalFullKernelFullQGradient.lean, lines 159-204, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4f.hex_83.Def_Chemotaxis_Paper2_IntervalFullKernelFullQGradient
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
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped ENNReal Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalFullKernelFullQGradient
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates

theorem Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q
    (omega : ℝ) :
    ∃ C > 0, ∀ q > 1, ∀ t > 0, ∀ f : ℝ → ℝ,
      MemLp f (ENNReal.ofReal q) (intervalMeasure 1) →
        lpNorm (intervalShiftedFullDivergenceOperator omega t f)
            (ENNReal.ofReal q) (intervalMeasure 1) ≤
          C * (1 + t ^ (-(1 / 2 : ℝ))) *
            Real.exp (-(omega * t)) *
              lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by sorry
