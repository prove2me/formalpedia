-- Prove2me | Theorems.hex_d9.hex_a6.Thm_rogozinStablePositiveLevelPassageFiniteV1
-- name    : rogozinStablePositiveLevelPassageFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:29:25.252546+00:00
-- url     : https://prove2.me/theorems/d9a6af5a-37da-5a42-a81f-bacac202e676
-- title:
--   Strictly stable positive-level passage is almost surely finite
-- statement:
--   The strictly stable path-scaling law makes the probability of crossing a positive level independent of the level. Immediate strict entrance into the positive half-line then forces unit probability by continuity along levels decreasing to zero.
-- source:
--   Kyprianou (2006), Chapter 7, Exercises 7.4 and 7.7

import Theorems.hex_f6.hex_82.Thm_rogozinStrictStableWholePathScalingV1
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem rogozinStablePositiveLevelPassageFiniteV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (alpha : ℝ) (ha : 0 < alpha) (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hEnter : P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1) :
    ∀ d : ℝ, 0 < d → P {w | firstEntranceTime X 0 (Ioi d) w ≠ ⊤} = 1 := by sorry
