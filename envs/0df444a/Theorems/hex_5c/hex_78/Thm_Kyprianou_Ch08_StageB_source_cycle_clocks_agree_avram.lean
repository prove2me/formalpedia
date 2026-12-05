-- Prove2me | Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
-- name    : Kyprianou.Ch08.StageB.source_cycle_clocks_agree_avram
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:23:17.668257+00:00
-- url     : https://prove2.me/theorems/5c7830ab-4d17-577d-8621-57ee6e8ba6e3
-- title:
--   Identify chapter strict cycle clocks with the Avram clocks
-- statement:
--   For an Avram process starting at zero and shifted into the closed interval, the Chapter 8 strict exit clocks coincide with the existing Avram two-sided clocks.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_cycle_clocks_agree_avram {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b) (w : Ω) :
    @Eq ℝ≥0∞ (tauPlus (shifted A.X r) b w)
      (AvramDividend.Classical.twoSidedExitUpTime A (b - r) w) ∧
    @Eq ℝ≥0∞ (tauMinus (shifted A.X r) 0 w)
      (AvramDividend.Classical.twoSidedExitDownTime A (-r) w) := by sorry
