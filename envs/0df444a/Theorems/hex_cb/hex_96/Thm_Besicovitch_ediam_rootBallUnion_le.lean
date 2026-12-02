-- Prove2me | Theorems.hex_cb.hex_96.Thm_Besicovitch_ediam_rootBallUnion_le
-- name    : Besicovitch.ediam_rootBallUnion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:49.95141+00:00
-- url     : https://prove2.me/theorems/cb96639f-d9b9-58bd-9f20-1d6079deb48a
-- title:
--   Besicovitch: ediam root Ball Union le
-- statement:
--   The diameter of the common root-ball union is bounded by root distance plus two radii.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/RootBalls.lean#L32-L67
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/RootBalls.lean#L32-L67

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_cc.hex_1e.Def_Besicovitch_BPC_RootBalls
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.ediam_rootBallUnion_le (x y : X) (r : ℝ) :
    Metric.ediam (rootBallUnion x y r) ≤ ENNReal.ofReal (dist x y + 2 * r) := by sorry
