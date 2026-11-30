-- Prove2me | Theorems.hex_54.hex_e1.Thm_Kyprianou_Ch05_exercise52RationalGapMeasurableV1
-- name    : Kyprianou.Ch05.exercise52RationalGapMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:20:32.853288+00:00
-- url     : https://prove2.me/theorems/54e1686b-957a-49e9-ad0a-d9bed9fe84c8
-- title:
--   The rational-coordinate strict gap event is measurable in path space
-- statement:
--   The rational-coordinate strict gap event is measurable in path space
-- source:
--   Kyprianou (2006), Exercise 5.2(ii), renewal comparison

import Mathlib
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exercise52RationalGapMeasurableV1
    (x u y : ℝ) :
    MeasurableSet {g : NNReal → ℝ | ∃ a b : ℚ, (a : ℝ) < x - y ∧ x + u < (b : ℝ) ∧
      (∀ q : ℚ, g (Real.toNNReal q) ≤ (a : ℝ) ∨ (b : ℝ) ≤ g (Real.toNNReal q)) ∧
      ∃ q : ℚ, (b : ℝ) ≤ g (Real.toNNReal q)} := by
  sorry
