-- Prove2me | Theorems.hex_8e.hex_34.Thm_Chemotaxis_Paper1_frozenElliptic_tendsto_atTop_of_U_tendsto
-- name    : Chemotaxis.Paper1.frozenElliptic_tendsto_atTop_of_U_tendsto
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:36:56.4292+00:00
-- url     : https://prove2.me/theorems/8e34e8e8-f870-5162-bcab-bf548ab7e8d5
-- title:
--   Conditional preservation of the zero right limit under the elliptic resolvent
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$ be chemotaxis parameters with $m,\alpha,\gamma\ge 1$. Here $m$ is the chemotactic flux exponent, $\alpha$ is the reaction exponent, $\gamma$ is the elliptic source exponent, and $\chi$ is the chemotactic coefficient, with no sign restriction. Let $U$ be a bounded continuous real-valued profile on $\mathbb R$ with $U(y)\ge 0$ for every $y\in\mathbb R$. For each observation point $x\in\mathbb R$, define the elliptic response by $V(x)=\frac12\int_{\mathbb R}e^{-|x-y|}U(y)^\gamma\,dy$, where $y$ is the spatial integration variable. Conditional on $U(x)\to 0$ as $x\to+\infty$, one has
--   $$
--   \lim_{x\to+\infty}V(x)=0.
--   $$
--
--   This result transfers the vanishing right far-field value of the profile to its elliptic response on the whole line.
-- source:
--   Chemotaxis/Paper1/TravelingWaveEstimatesBase.lean, lines 1544-1650, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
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
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.frozenElliptic_tendsto_atTop_of_U_tendsto
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_lim : Tendsto U atTop (𝓝 0)) :
    Tendsto (frozenElliptic p U) atTop (𝓝 0) := by sorry
