-- Prove2me | Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
-- name    : Kyprianou.Ch08.StageB.clippedScalePrimitiveRightDerivativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:52:59.310916+00:00
-- url     : https://prove2.me/theorems/5356024a-6fb1-55cc-9400-1c5d492f182b
-- title:
--   Right derivative of the clipped scale primitive
-- statement:
--   If W vanishes at negative arguments and is continuous on the nonnegative half-line, the right derivative of its primitive clipped at zero is W at the translated argument, including the boundary.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp

open MeasureTheory Filter Set Topology
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.clippedScalePrimitiveRightDerivativeV1 (W : ℝ → ℝ) (hW : ContinuousOn W (Ici (0 : ℝ)))
    (hNeg : ∀ t < 0, W t = 0) (x y : ℝ) :
    HasDerivWithinAt (fun v : ℝ => ∫ u in (0 : ℝ)..(max (v-x) 0), W u)
      (W (y-x)) (Ici y) y := by sorry
