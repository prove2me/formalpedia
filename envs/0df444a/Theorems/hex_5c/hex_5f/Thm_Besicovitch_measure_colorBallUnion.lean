-- Prove2me | Theorems.hex_5c.hex_5f.Thm_Besicovitch_measure_colorBallUnion
-- name    : Besicovitch.measure_colorBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:25.914031+00:00
-- url     : https://prove2.me/theorems/5c5f0b7f-6cde-5791-ae07-66677cb1f976
-- title:
--   Besicovitch: measure color Ball Union
-- statement:
--   The measure of a disjoint single-color ball union is the sum of its ball measures.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L80-L93
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L80-L93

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
variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Besicovitch.measure_colorBallUnion {support : Finset SixPointIndex}
    (center : support → X)
    (radius : support → ℝ) (color : SixPointColor) (μ : Measure X)
    (hdisjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j))) :
    μ (colorBallUnion support center radius color) =
      ∑ i : {i : support // i.1.1 = color}, μ (Metric.ball (center i.1) (radius i.1)) := by sorry
