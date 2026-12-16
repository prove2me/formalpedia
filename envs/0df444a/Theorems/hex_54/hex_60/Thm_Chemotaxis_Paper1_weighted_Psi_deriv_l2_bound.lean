-- Prove2me | Theorems.hex_54.hex_60.Thm_Chemotaxis_Paper1_weighted_Psi_deriv_l2_bound
-- name    : Chemotaxis.Paper1.weighted_Psi_deriv_l2_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:50.967189+00:00
-- url     : https://prove2.me/theorems/54600ba9-237e-52cb-80bb-d89384f47140
-- title:
--   Conditional squared-integral bound for the derivative of an exponentially weighted elliptic resolvent
-- statement:
--   Let $\eta\in\mathbb R$ satisfy $0<\eta<1$. Let $s\colon\mathbb R\to\mathbb R$ be a continuous bounded source and assume that $y\mapsto(e^{\eta y}s(y))^2$ is Lebesgue integrable. The whole-line elliptic resolvent with unit decay and unit source coefficient is $v(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}s(y)\,dy$, where $x$ is the observation point and $y$ is the source variable. Set $w(x)=e^{\eta x}v(x)$ and write $w'$ for its ordinary spatial derivative. Under these conditions the following conclusions hold.
--
--   1. The function $x\mapsto |w'(x)|^2$ is Lebesgue integrable.
--   2. Its integral satisfies
--
--   $$
--   \int_{\mathbb R}|w'(x)|^2\,dx
--   \le
--   \int_{\mathbb R}(e^{\eta y}s(y))^2\,dy.
--   $$
--
--   The estimate controls the derivative of the weighted resolvent itself, rather than only the weighted derivative of the resolvent, with unit constant in the squared-integral bound.
-- source:
--   Chemotaxis/Paper1/Lemma53Full.lean, lines 938-1092, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.weighted_Psi_deriv_l2_bound
    {eta : ℝ} (heta_pos : 0 < eta) (heta_one : eta < 1)
    {s : ℝ → ℝ} (hs : IsCUnifBdd s)
    (hq_sq : Integrable
      (fun y => (Real.exp (eta * y) * s y) ^ 2)) :
    Integrable
        (fun x =>
          |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) ∧
      (∫ x : ℝ,
          |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) ≤
        ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by sorry
