-- Prove2me | Theorems.hex_ba.hex_15.Thm_Chemotaxis_Paper3_weighted_singular_quadratic_convolution_le
-- name    : Chemotaxis.Paper3.weighted_singular_quadratic_convolution_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:54:00.813263+00:00
-- url     : https://prove2.me/theorems/ba15bd6e-57d3-541f-90dd-5d1120c66ea1
-- title:
--   Exponential bound for a singular convolution with quadratic decay
-- statement:
--   Let $\theta$ be a real singularity exponent with $0<\theta<1$, let $\omega$ be the real kernel decay rate, and let $\rho$ be the real output decay rate with $0<\rho<\omega$. For every real observation time $t\ge0$, with $s$ the integration time and $\Gamma$ the Euler gamma function,
--
--   $$
--   \int_0^t (t-s)^{-\theta}e^{-\omega(t-s)}e^{-2\rho s}\,ds
--   \le e^{-\rho t}(\omega-\rho)^{\theta-1}\Gamma(1-\theta).
--   $$
--
--   The bound controls the convolution of a kernel singular at zero elapsed time with an input decaying at rate $2\rho$. The constant multiplying $e^{-\rho t}$ is the full mass of the singular kernel with the reduced decay rate $\omega-\rho$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainDuhamelConvolution.lean, lines 55-190, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real

theorem Chemotaxis.Paper3.weighted_singular_quadratic_convolution_le
    {theta omega rate t : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hrate : 0 < rate) (hromega : rate < omega) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s)) ≤
      Real.exp (-rate * t) *
        reservedSingularKernelMass theta (omega - rate) := by sorry
