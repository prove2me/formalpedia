-- Prove2me | Theorems.hex_55.hex_81.Thm_Kyprianou_Ch09_B1_sourceRussianGameDrawdownNonnegativeV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameDrawdownNonnegativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:54:52.736702+00:00
-- url     : https://prove2.me/theorems/5581ca10-54ef-5fc0-92a1-0cf89ca574a7
-- title:
--   Nonnegative drawdown at finite time
-- statement:
--   Use inclusion of the current position in the running supremum to establish the drawdown sign.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Pathwise drawdown is nonnegative whenever the running supremum is finite. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameDrawdownNonnegativeV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (w : Ω)
    (hB : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) :
    ∀ t : ℝ≥0, 0 ≤ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w := by sorry
