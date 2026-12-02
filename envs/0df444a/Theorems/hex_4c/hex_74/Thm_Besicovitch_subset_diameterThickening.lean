-- Prove2me | Theorems.hex_4c.hex_74.Thm_Besicovitch_subset_diameterThickening
-- name    : Besicovitch.subset_diameterThickening
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:23.807749+00:00
-- url     : https://prove2.me/theorems/4c74f320-2397-5001-81eb-027b7e74e26a
-- title:
--   Besicovitch: subset diameter Thickening
-- statement:
--   A set is contained in every positive-radius diameter thickening.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L62-L64
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L62-L64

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

theorem Besicovitch.subset_diameterThickening {p : ℝ} {s : Set X}
    (hpositive : 0 < p * Metric.diam s) : s ⊆ diameterThickening p s := by sorry
