-- Prove2me | Theorems.hex_cd.hex_e9.Thm_Chemotaxis_Paper1_Lemma_2_4_direct
-- name    : Chemotaxis.Paper1.Lemma_2_4_direct
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:52.072041+00:00
-- url     : https://prove2.me/theorems/cde96be4-c60c-5759-b5aa-1522a44241a9
-- title:
--   Conditional exponential upper bound for the chemotactic potential on the real line
-- statement:
--   Let $M$ and $k$ be real numbers with $M\geq 1$ and $0<k<1$. Let $u$ be a continuous real-valued function on $\mathbb R$ that is bounded in the sense that there exists a finite constant $B\geq 0$ such that $|u(x)|\leq B$ for every $x\in\mathbb R$. Assume that $0\leq u(x)\leq\min\{M,e^{-kx}\}$ for every $x\in\mathbb R$. No boundary conditions are imposed. Define the chemotactic potential at $x\in\mathbb R$ by $v(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}u(y)\,dy$, where $y$ is the integration variable and $|x-y|$ is the distance between $x$ and $y$. Under these hypotheses the following conditional estimate holds for every $x\in\mathbb R$.
--
--   $$
--   v(x)\leq\min\left\{M,\frac{e^{-kx}}{1-k^2}\right\}.
--   $$
--
--   The estimate transfers the pointwise upper envelope for $u$ to the chemotactic potential. It retains the constant cap $M$ and the exponential rate $k$, with the exponential coefficient multiplied by $(1-k^2)^{-1}$.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 2.4, PDF p. 12.
-- source:
--   Chemotaxis/Paper1/TravelingWaveEstimatesBase.lean, lines 1107-1123, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.Lemma_2_4_direct
    {M k : ℝ} (hM : 1 ≤ M) (hk : 0 < k) (hk1 : k < 1)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_bound : ∀ x, u x ≤ min M (Real.exp (-k * x))) :
    ∀ x, Psi u 1 1 x ≤ min M (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by sorry
