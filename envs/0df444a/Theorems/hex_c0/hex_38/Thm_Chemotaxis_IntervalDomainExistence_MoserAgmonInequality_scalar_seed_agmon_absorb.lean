-- Prove2me | Theorems.hex_c0.hex_38.Thm_Chemotaxis_IntervalDomainExistence_MoserAgmonInequality_scalar_seed_agmon_absorb
-- name    : Chemotaxis.IntervalDomainExistence.MoserAgmonInequality.scalar_seed_agmon_absorb
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:56.411768+00:00
-- url     : https://prove2.me/theorems/c0381d48-3715-573d-87cc-50f4c90c07ee
-- title:
--   Conditional scalar Agmon absorption from a seed exponent
-- statement:
--   Let $M,S,G\geq 0$ be real numbers, with $M$ the seed bound parameter, $S$ the quantity subject to the scalar constraint, and $G$ the dissipation input. Let the real seed exponent $p_0$ and the real exponent $p$ satisfy $0<p_0\leq p$. Let the real increment $\rho$ satisfy $0<\rho<2p_0$, and let $\varepsilon>0$ be the prescribed real dissipation coefficient. Set $\theta=(p-p_0)/p$, $\alpha=(p+\rho-p_0)/p$, and $\eta=(\theta+\alpha)/2$. Define $c=2M+2\sqrt{M(M/\varepsilon)}$ and $B=\max\{1,(4c+1)^{1/(1-\eta)}\}$. Conditional on $S\leq 2M S^\theta+2\sqrt{M S^\theta}\sqrt G$, where the square roots are nonnegative, one has
--   $$
--   M S^\alpha\leq \varepsilon G+M B^\alpha.
--   $$
--
--   The estimate bounds the higher-power scalar quantity by a prescribed multiple of the dissipation and an explicit remainder depending only on $M$, the two exponents, the increment, and the chosen coefficient.
-- source:
--   Chemotaxis/PDE/Interval/MoserAgmonInequality.lean, lines 304-426, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval
open Chemotaxis
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

theorem Chemotaxis.IntervalDomainExistence.MoserAgmonInequality.scalar_seed_agmon_absorb
    {M S G p p0 rho eps : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hp0 : 0 < p0) (hp : p0 ≤ p)
    (hrho : 0 < rho) (hrho_lt : rho < 2 * p0)
    (heps : 0 < eps)
    (hSineq :
      S ≤ 2 * M * S ^ ((p - p0) / p) +
        2 * Real.sqrt (M * S ^ ((p - p0) / p)) * Real.sqrt G) :
    M * S ^ ((p + rho - p0) / p) ≤
      eps * G + scalarSeedAgmonAbsorbConstant M p p0 rho eps := by sorry
