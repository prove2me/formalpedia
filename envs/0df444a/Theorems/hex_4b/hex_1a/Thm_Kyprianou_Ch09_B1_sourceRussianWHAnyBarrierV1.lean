-- Prove2me | Theorems.hex_4b.hex_1a.Thm_Kyprianou_Ch09_B1_sourceRussianWHAnyBarrierV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWHAnyBarrierV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:54:16.361301+00:00
-- url     : https://prove2.me/theorems/4b1a2c87-5332-595a-9494-2536855ca065
-- title:
--   Original-clock Wiener–Hopf integral at an arbitrary barrier
-- statement:
--   Use the weighted resolvent and the original-clock laws to evaluate the cut-off continuation at any positive barrier.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open Kyprianou.Ch09.B1

/-- Closed form of the direct original-measure Russian tail resolvent
from the exact exponential supremum law and independent drawdown CDF. -/

theorem Kyprianou.Ch09.B1.sourceRussianWHAnyBarrierV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S D : Ω → ℝ) (x z q φ : ℝ) (W : ℝ → ℝ)
    (hS : AEMeasurable S P) (hD : AEMeasurable D P) (hInd : IndepFun S D P)
    (hx : 0 ≤ x) (hφ : 1 < φ) (hSLaw : P.map S = expMeasure φ)
    (hν0 : (P.map D) (Iio 0) = 0)
    (hWneg : ∀ y < 0, W y = 0) (hWcont : ContinuousOn W (Ici 0))
    (hZcont : Continuous (scaleZ q W))
    (hCDF : ∀ y ≥ 0, cdf (P.map D) y = q / φ * W y -
      q * ∫ s in (0 : ℝ)..y, W s) :
    (∫ ω, if z < D ω + (max x (S ω) - S ω) then Real.exp (max x (S ω)) else 0 ∂P) =
      Real.exp x * scaleZ q W (z-x) +
        Real.exp ((1-φ)*x) * ((scaleZ q W z - q*W z)/(φ-1)) := by sorry
