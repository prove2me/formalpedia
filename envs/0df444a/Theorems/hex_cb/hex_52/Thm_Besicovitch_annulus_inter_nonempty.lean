-- Prove2me | Theorems.hex_cb.hex_52.Thm_Besicovitch_annulus_inter_nonempty
-- name    : Besicovitch.annulus_inter_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:14.037761+00:00
-- url     : https://prove2.me/theorems/cb52f01c-b64d-5f45-9035-195e25027401
-- title:
--   Besicovitch: annulus inter nonempty
-- statement:
--   A lower ball-mass bound and a small loss outside the core leave a core point in the outer
--   annulus.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean#L33-L75
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean#L33-L75

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Besicovitch.annulus_inter_nonempty {mu : Measure X} [IsFiniteMeasure mu]
    (hmu : IsStraightMeasure mu) {F : Set X}
    {z : X} {sigma alpha rho : ℝ}
    (hsigma : 0 < sigma) (halpha_pos : 0 < alpha) (halpha : alpha < 28) (hrho : 0 < rho)
    (hball : ENNReal.ofReal (2 * sigma * rho) < mu (Metric.ball z rho))
    (hloss : mu (Metric.ball z rho \ F) < ENNReal.ofReal (sigma * alpha / 28 * rho)) :
    ((Metric.ball z rho \ Metric.ball z (sigma * rho / 2)) ∩ F).Nonempty := by sorry
