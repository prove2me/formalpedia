-- Prove2me | Theorems.hex_97.hex_c2.Thm_Besicovitch_ediam_openConvexHull
-- name    : Besicovitch.ediam_openConvexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:28.906898+00:00
-- url     : https://prove2.me/theorems/97c2a2f1-3dc0-588d-bf43-e4f03339872e
-- title:
--   Besicovitch: ediam open Convex Hull
-- statement:
--   Passing from an open set to its open convex hull does not change its extended diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L102-L106
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L102-L106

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.ediam_openConvexHull {s : Set E} (hs : IsOpen s) :
    Metric.ediam (openConvexHull s) = Metric.ediam s := by sorry
