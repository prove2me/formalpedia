-- Prove2me | Theorems.hex_a8.hex_ce.Thm_Kyprianou_Ch09_B1_sourceRussianWHClockCalculusV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWHClockCalculusV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:47:29.765615+00:00
-- url     : https://prove2.me/theorems/a8cefd11-0834-5777-b7ee-8e9e94af90c2
-- title:
--   Strict-tail calculus for the exponential-clock Russian-option reward
-- statement:
--   The original-measure clock reward is reduced to an integral against the supremum law by conditioning on an independent drawdown. The drawdown distribution function gives its strict upper tail on the full real line, including a possible atom at zero. Splitting the remaining exponential supremum integral at the initial maximum gives a finite-interval term and an explicit exponential tail term, for any drawdown barrier.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Kyprianou.Ch09.B1

theorem Kyprianou.Ch09.B1.sourceRussianWHClockCalculusV1 : (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S D : Ω → ℝ) (x z φ : ℝ)
    (hS : AEMeasurable S P) (hD : AEMeasurable D P)
    (hInd : IndepFun S D P)
    (hφ : 0 < φ) (hSLaw : P.map S = expMeasure φ)
    (hExp : Integrable Real.exp (expMeasure φ)) ,
    (∫ ω, if z < D ω + (max x (S ω) - S ω) then Real.exp (max x (S ω)) else 0 ∂P) =
      ∫ u, Real.exp (max x u) * (P.map D).real (Ioi (z - max x u + u)) ∂expMeasure φ) ∧
  (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q φ : ℝ) (W : ℝ → ℝ) (hν : ν (Iio 0) = 0)
    (hNeg : ∀ y < 0, W y = 0)
    (hCDF : ∀ y ≥ 0, cdf ν y = q / φ * W y - q * ∫ s in (0 : ℝ)..y, W s) ,
    ∀ y, ν.real (Ioi y) = scaleZ q W y - q / φ * W y) ∧
  (∀ (p x z : ℝ) (G : ℝ → ℝ)
    (hp : 1 < p) (hx : 0 ≤ x)
    (hInt : IntervalIntegrable (fun s => p * Real.exp (-p * s) * G (z - x + s))
      volume 0 x) ,
    (∫ s, Real.exp (max x s) * G (z - max x s + s) ∂expMeasure p) =
      Real.exp x * ((∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) +
        Real.exp (-p * x) * (p * G z / (p - 1)))) := by sorry
