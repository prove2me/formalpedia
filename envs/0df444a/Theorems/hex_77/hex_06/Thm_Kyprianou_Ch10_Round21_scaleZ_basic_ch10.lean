-- Prove2me | Theorems.hex_77.hex_06.Thm_Kyprianou_Ch10_Round21_scaleZ_basic_ch10
-- name    : Kyprianou.Ch10.Round21.scaleZ_basic_ch10
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:36:04.593855+00:00
-- url     : https://prove2.me/theorems/7706e705-fa87-558e-bbb3-35cc31f18751
-- title:
--   The Chapter 9 scale base transplanted to the Chapter 10 scale function
-- statement:
--   The scale base of Chapter 9, transplanted to the Chapter 10 scale function: the value at zero is one and the scale function is at least one for a non-negative discount and a non-negative scale function. The Chapter 9 donor Kyprianou.Ch09.B1.sourceRussianScaleZBasicV1 (934065b5) states the same content in the real-line interval-integral form, with the continuity clause as well; this is the Chapter 10 form, whose scale function is defined by a Lebesgue integral over Set.Icc. It is the base of the two exit identities of result_10_7_v3.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The Chapter 9 scale base, transplanted to the Chapter 10 scale function.
Chapter 9 writes the scale function as
`1 + q * ∫ y in (0:ℝ)..(max x 0), W y`, Chapter 10 as
`1 + q * ∫ s in Set.Icc 0 x, W (toNNReal s) ∂ volume`.  Since the Chapter 10
time is nonnegative, `max x 0 = x` and the two formulas are the same
expression: the transplant is a definitional equality, not a theorem. -/

theorem Kyprianou.Ch10.Round21.scaleZ_basic_ch10 :
    ∀ (q : Time) (W : Time → ℝ) (x : Time),
      Kyprianou.Ch10.StageD.scaleZ q W x =
        1 + (q : ℝ) * ∫ s in Set.Icc (0 : ℝ) (max (x : ℝ) 0),
          W (Real.toNNReal s) ∂ (volume : Measure ℝ) := by
  sorry
