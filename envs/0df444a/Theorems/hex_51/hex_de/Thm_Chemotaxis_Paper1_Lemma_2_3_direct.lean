-- Prove2me | Theorems.hex_51.hex_de.Thm_Chemotaxis_Paper1_Lemma_2_3_direct
-- name    : Chemotaxis.Paper1.Lemma_2_3_direct
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:52.576113+00:00
-- url     : https://prove2.me/theorems/51de141c-5595-58b9-94f0-16e46ae2d33b
-- title:
--   Pointwise derivative bound for the chemotactic potential on the real line
-- statement:
--   Let $l$ and $\mu$ be positive real parameters, with $\sqrt{l}$ setting the exponential decay rate of the kernel and $\mu$ scaling the potential. Let $u$ be a continuous real-valued function on $\mathbb{R}$ such that $u(y)\ge 0$ for every $y\in\mathbb{R}$ and there exists a real constant $M$ with $|u(y)|\le M$ for every $y\in\mathbb{R}$. At each $x\in\mathbb{R}$, define the chemotactic potential by
--   $$
--   \Psi(x)=\frac{\mu}{2\sqrt{l}}\int_{\mathbb{R}} e^{-\sqrt{l}|x-y|}u(y)\,dy,
--   $$
--   where $y$ is the integration variable and $|\cdot|$ denotes absolute value. No boundary condition is imposed. Writing $\Psi'(x)$ for the derivative with respect to $x$, the estimate is
--   $$
--   |\Psi'(x)|\le \sqrt{l}\,\Psi(x)\qquad\text{for every }x\in\mathbb{R}.
--   $$
--
--   The estimate controls the magnitude of the spatial derivative of the chemotactic potential by the value of the potential at the same point, with factor $\sqrt{l}$.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 2.3, PDF p. 12.
-- source:
--   Chemotaxis/Paper1/TravelingWaveEstimatesBase.lean, lines 1099-1105, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper1.Lemma_2_3_direct
    {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u)
    (hu_nonneg : ∀ x, 0 ≤ u x) :
    ∀ x, |deriv (fun z => Psi u l mu z) x| ≤ Real.sqrt l * Psi u l mu x := by sorry
