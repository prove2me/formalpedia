-- Prove2me | Theorems.hex_cc.hex_09.Thm_Besicovitch_finiteBallUnion_eq_union_colorBallUnion
-- name    : Besicovitch.finiteBallUnion_eq_union_colorBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:25.83449+00:00
-- url     : https://prove2.me/theorems/cc0911d3-9f16-56e0-99f4-e89e8a5b6d54
-- title:
--   Besicovitch: finite Ball Union eq union color Ball Union
-- statement:
--   The full ball union is the union of its red and blue parts.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L50-L61
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L50-L61

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]

theorem Besicovitch.finiteBallUnion_eq_union_colorBallUnion (support : Finset SixPointIndex)
    (center : support → X) (radius : support → ℝ) :
    finiteBallUnion support center radius = colorBallUnion support center radius .red ∪
      colorBallUnion support center radius .blue := by sorry
