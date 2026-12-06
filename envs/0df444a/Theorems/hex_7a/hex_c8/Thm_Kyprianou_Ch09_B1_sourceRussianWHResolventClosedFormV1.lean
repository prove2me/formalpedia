-- Prove2me | Theorems.hex_7a.hex_c8.Thm_Kyprianou_Ch09_B1_sourceRussianWHResolventClosedFormV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWHResolventClosedFormV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:24:51.487486+00:00
-- url     : https://prove2.me/theorems/7ac806b1-9242-5ae2-a729-515cab9b04ce
-- title:
--   Closed form for the original-measure reflected Russian resolvent
-- statement:
--   Evaluate the exponential-clock expectation of the nonnegative reflected reward by the independent Wiener–Hopf factors, using the scale-function tail and the exponential law of the supremum.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_a8.hex_ce.Thm_Kyprianou_Ch09_B1_sourceRussianWHClockCalculusV1
import Theorems.hex_6e.hex_03.Thm_Kyprianou_Ch09_B1_sourceRussianWeightedResolventFTCV1
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open Kyprianou.Ch09.B1

/-- Closed form of the direct original-measure Russian tail resolvent
from the exact exponential supremum law and independent drawdown CDF. -/

theorem Kyprianou.Ch09.B1.sourceRussianWHResolventClosedFormV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S D : Ω → ℝ) (x z q φ : ℝ) (W : ℝ → ℝ)
    (hS : AEMeasurable S P) (hD : AEMeasurable D P) (hInd : IndepFun S D P)
    (hx : 0 ≤ x) (hφ : 1 < φ) (hSLaw : P.map S = expMeasure φ)
    (hν0 : (P.map D) (Iio 0) = 0)
    (hWneg : ∀ y < 0, W y = 0) (hWcont : ContinuousOn W (Ici 0))
    (hZcont : Continuous (scaleZ q W))
    (hz : scaleZ q W z = q * W z)
    (hCDF : ∀ y ≥ 0, cdf (P.map D) y = q / φ * W y -
      q * ∫ s in (0 : ℝ)..y, W s) :
    (∫ ω, if z < D ω + (max x (S ω) - S ω) then Real.exp (max x (S ω)) else 0 ∂P) =
      Real.exp x * scaleZ q W (z-x) := by sorry
