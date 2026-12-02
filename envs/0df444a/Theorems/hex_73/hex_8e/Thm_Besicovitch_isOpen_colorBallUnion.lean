-- Prove2me | Theorems.hex_73.hex_8e.Thm_Besicovitch_isOpen_colorBallUnion
-- name    : Besicovitch.isOpen_colorBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:23.927162+00:00
-- url     : https://prove2.me/theorems/738ef777-6184-5775-96f8-8bdbf3210748
-- title:
--   Besicovitch: is Open color Ball Union
-- statement:
--   A single-color finite ball union is open.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L64-L68
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L64-L68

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

theorem Besicovitch.isOpen_colorBallUnion (support : Finset SixPointIndex)
    (center : support → X)
    (radius : support → ℝ) (color : SixPointColor) :
    IsOpen (colorBallUnion support center radius color) := by sorry
