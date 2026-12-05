-- Prove2me | Theorems.hex_7a.hex_27.Thm_Kyprianou_Ch08_StageB_source_terminal_overshoot_markov_subtraction
-- name    : Kyprianou.Ch08.StageB.source_terminal_overshoot_markov_subtraction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:10:01.877811+00:00
-- url     : https://prove2.me/theorems/7a272112-f7e0-5c2d-8e36-4f0f47c4580b
-- title:
--   Two-sided downward overshoot by strong Markov subtraction
-- statement:
--   The lower overshoot probability before upper exit is the one-sided probability from the initial point, minus the product of upper-first probability and the one-sided lower overshoot probability starting at the upper barrier.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit

open MeasureTheory Filter Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_terminal_overshoot_markov_subtraction (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (x a y : ℝ) (ha : 0 < a) (hxa : x ≤ a) :
    let L := tauMinus (shifted D.X x) 0
    let U := tauPlus (shifted D.X x) a
    let E (b : ℝ) := {w | let T := tauMinus (shifted D.X b) 0 w
      T ≠ ⊤ ∧ -(b + D.X (T.untopD 0) w) ≤ y}
    (P {w | L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y}).toReal =
      (P (E x)).toReal - (P {w | U w < L w}).toReal * (P (E a)).toReal := by sorry
