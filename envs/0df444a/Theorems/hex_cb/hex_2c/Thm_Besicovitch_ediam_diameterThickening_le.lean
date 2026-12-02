-- Prove2me | Theorems.hex_cb.hex_2c.Thm_Besicovitch_ediam_diameterThickening_le
-- name    : Besicovitch.ediam_diameterThickening_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:43.515757+00:00
-- url     : https://prove2.me/theorems/cb2c5070-18de-5b45-bab1-a49447f7f845
-- title:
--   Besicovitch: ediam diameter Thickening le
-- statement:
--   The extended diameter of a nonnegative diameter thickening obeys the same linear bound.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L51-L59
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L51-L59

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.ediam_diameterThickening_le {p : ℝ} (hp : 0 ≤ p) {s : Set X}
    (hs : IsBounded s) :
    Metric.ediam (diameterThickening p s) ≤
      ENNReal.ofReal (2 * p + 1) * Metric.ediam s := by sorry
