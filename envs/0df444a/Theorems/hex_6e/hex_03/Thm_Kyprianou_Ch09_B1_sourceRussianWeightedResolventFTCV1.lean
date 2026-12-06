-- Prove2me | Theorems.hex_6e.hex_03.Thm_Kyprianou_Ch09_B1_sourceRussianWeightedResolventFTCV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWeightedResolventFTCV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:30:10.638391+00:00
-- url     : https://prove2.me/theorems/6e034f85-fe11-5af2-9f76-caae5238fbde
-- title:
--   Weighted scale calculus for the original-measure Russian resolvent
-- statement:
--   Let Φ>1 and G(y)=Z(y)−qW(y)/Φ. At a root z of Z−qW, the split exponential-clock integral of G equals Z(z−x) for x≥0.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Weighted scale-function calculus behind the direct original-measure
Russian resolvent. The tail factor is the Wiener--Hopf law of the drawdown
at exponential time; the stop equation cancels the boundary term. -/

theorem Kyprianou.Ch09.B1.sourceRussianWeightedResolventFTCV1 (q p x z : ℝ) (W : ℝ → ℝ)
    (hp : 1 < p) (hx : 0 ≤ x)
    (hWneg : ∀ u < 0, W u = 0)
    (hWcont : ContinuousOn W (Ici 0))
    (hZcont : Continuous (scaleZ q W))
    (hz : scaleZ q W z = q * W z)
    (G : ℝ → ℝ)
    (hG : ∀ y, G y = scaleZ q W y - q / p * W y)
    (hInt : IntervalIntegrable (fun s => p * Real.exp (-p * s) * G (z - x + s))
      volume 0 x) :
    (∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) +
      Real.exp (-p * x) * (p * G z / (p - 1)) =
      scaleZ q W (z - x) := by sorry
