-- Prove2me | Theorems.hex_86.hex_b8.Thm_Kyprianou_Ch08_StageB_claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1
-- name    : Kyprianou.Ch08.StageB.claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:50:27.206109+00:00
-- url     : https://prove2.me/theorems/86b8dcf3-2d78-5199-99ab-1057cb42aa9d
-- title:
--   Jump exactly to zero has zero diagonal mass under a Lebesgue reserve
-- statement:
--   The integral of the component jump measure of the singleton cancelling a reserve, integrated against Lebesgue reserve, is zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1 (ν : Measure ℝ) [SFinite ν] :
    (∫⁻ y : ℝ, ν {z : ℝ | y+z=0} ∂volume) = 0 := by sorry
