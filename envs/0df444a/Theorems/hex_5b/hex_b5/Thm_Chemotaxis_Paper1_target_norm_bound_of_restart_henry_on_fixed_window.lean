-- Prove2me | Theorems.hex_5b.hex_b5.Thm_Chemotaxis_Paper1_target_norm_bound_of_restart_henry_on_fixed_window
-- name    : Chemotaxis.Paper1.target_norm_bound_of_restart_henry_on_fixed_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:54:00.414677+00:00
-- url     : https://prove2.me/theorems/5bb595ce-601e-53df-ad76-8425f12da4ee
-- title:
--   Conditional terminal norm bound from a fixed restart window
-- statement:
--   Let $t>0$ be the target time and let $H$ be a window length with $0<H\le t/2$. Let $P\colon\mathbb R\to L^2(\mathbb R;\mathbb R)$ be integrable on $[0,t]$ with respect to Lebesgue measure. The notation $L^2(\mathbb R;\mathbb R)$ denotes the real square-integrable functions on the whole spatial line, and $\|\cdot\|_2$ is their norm. Assume $\|P(s)\|_2\le X_0$ for every $s\in[0,t]$ and $X_0\le K_0+|\delta^{-1}|K_1$, where $X_0,K_0,K_1\ge0$ and $\delta\in\mathbb R\setminus\{0\}$. Here $X_0$ is a crude uniform bound, $K_0$ and $K_1$ control its size, and $\delta^{-1}$ is the reciprocal of $\delta$.
--
--   Let $A_0,A_1\ge0$ be the singular and constant restart coefficients, $F\ge0$ the forcing bound, $D_0,D_1\ge0$ the forcing coefficients, and $C_0,C_1\ge0$ the constant and singular kernel coefficients. For every restart time $a$ and evaluation time $r$ with $0<a<r\le t$, assume
--
--   $$
--   \|P(r)\|_2\le A_0(r-a)^{-1/2}+A_1+F\bigl(D_0(r-a)+2D_1\sqrt{r-a}\bigr)+\int_a^r\bigl(C_0+C_1(r-s)^{-1/2}\bigr)\|P(s)\|_2\,ds.
--   $$
--
--   Here $s$ is the time integration variable. Assume also $2C_0H+\pi C_1\sqrt H<1$, where $\pi$ is the circle constant. Under these conditions,
--
--   $$
--   \sqrt H\,\|P(t)\|_2\le\frac{\bigl(A_0+A_1+F(D_0H+2D_1\sqrt H)\bigr)(1+\sqrt H)}{1-(2C_0H+\pi C_1\sqrt H)}.
--   $$
--
--   The result converts the family of restart inequalities into an explicit terminal norm estimate on a fixed window. The smallness condition makes the denominator positive, and the estimate does not contain the crude bound $X_0$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQTargetHenry.lean, lines 32-176, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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

open MeasureTheory Real Set
open scoped Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.target_norm_bound_of_restart_henry_on_fixed_window
    {t H A0 A1 F D0 D1 C0 C1 X0 K0 K1 delta : ℝ}
    (ht : 0 < t)
    (hH : 0 < H) (hHt : H ≤ t / 2)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hF : 0 ≤ F)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hX0 : 0 ≤ X0) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hdelta : delta ≠ 0)
    (P : ℝ → WholeLineRealL2)
    (hPint : IntervalIntegrable P volume 0 t)
    (hPbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖P s‖ ≤ X0)
    (hXcrude : X0 ≤ K0 + |delta⁻¹| * K1)
    (hsmall : 2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1)
    (hrestart : ∀ a r : ℝ, 0 < a → a < r → r ≤ t →
      ‖P r‖ ≤
        A0 * (r - a) ^ (-(1 / 2 : ℝ)) + A1 +
          F * (D0 * (r - a) + 2 * D1 * Real.sqrt (r - a)) +
          ∫ s in a..r,
            (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * ‖P s‖) :
    Real.sqrt H * ‖P t‖ ≤
      ((A0 + A1 + F * (D0 * H + 2 * D1 * Real.sqrt H)) *
        (1 + Real.sqrt H)) /
      (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by sorry
