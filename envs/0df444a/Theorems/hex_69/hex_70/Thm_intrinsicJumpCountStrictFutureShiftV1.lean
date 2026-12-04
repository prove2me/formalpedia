-- Prove2me | Theorems.hex_69.hex_70.Thm_intrinsicJumpCountStrictFutureShiftV1
-- name    : intrinsicJumpCountStrictFutureShiftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:58:03.546276+00:00
-- url     : https://prove2.me/theorems/697088ea-7578-551b-ae6d-921f9e34bddd
-- title:
--   Exact original jump count under a positive-time shift
-- statement:
--   Translate the jump times in the intrinsic count, preserving every mark by subtracting the same starting value from the path and its left limits.

import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Kyprianou.Ch04
open scoped NNReal ENNReal
set_option autoImplicit false

theorem intrinsicJumpCountStrictFutureShiftV1
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω) (s u : NNReal)
    (hx : Measurable (fun t => X t w)) (hl : Measurable (fun t => L t w))
    (B : Set ℝ) (hB : MeasurableSet B) :
    pathJumpMeasure X L w (Ioc (s : ℝ) ((s + u : NNReal) : ℝ) ×ˢ B) =
      pathJumpMeasure (fun t v => X (s + t) v - X s v) (fun t v => L (s + t) v - X s v) w
        (Ioc (0 : ℝ) (u : ℝ) ×ˢ B)  := by sorry
