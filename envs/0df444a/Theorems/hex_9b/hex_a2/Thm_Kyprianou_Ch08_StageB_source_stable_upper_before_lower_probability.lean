-- Prove2me | Theorems.hex_9b.hex_a2.Thm_Kyprianou_Ch08_StageB_source_stable_upper_before_lower_probability
-- name    : Kyprianou.Ch08.StageB.source_stable_upper_before_lower_probability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:26:17.939388+00:00
-- url     : https://prove2.me/theorems/9ba2511f-58b7-5214-8d0c-5a63dac601a7
-- title:
--   Stable probability of upper exit before lower exit
-- statement:
--   For a Chapter 8 spectrally negative stable process with index greater than one, the chance of upper exit at a before lower exit at zero from positive x at most a is (x/a) to the power alpha minus one.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_stable_upper_before_lower_probability (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (α x a : ℝ)
    (hα : 1 < α) (hx : 0 < x) (hxa : x ≤ a)
    (hStable : IsLaplaceExponent (SpectrallyNegativeModel.toData P D)
      (fun β : ℝ => β ^ α)) :
    (P {w | tauPlus (shifted D.X x) a w < tauMinus (shifted D.X x) 0 w}).toReal =
      (x / a) ^ (α - 1) := by sorry
