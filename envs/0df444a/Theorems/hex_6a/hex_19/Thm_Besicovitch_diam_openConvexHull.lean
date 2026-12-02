-- Prove2me | Theorems.hex_6a.hex_19.Thm_Besicovitch_diam_openConvexHull
-- name    : Besicovitch.diam_openConvexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:05.07379+00:00
-- url     : https://prove2.me/theorems/6a19f51d-bae6-499a-9deb-cfb97f624772
-- title:
--   Besicovitch: diam open Convex Hull
-- statement:
--   Passing from an open set to its open convex hull does not change its diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L109-L124
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L109-L124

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

theorem Besicovitch.diam_openConvexHull {s : Set E} (hs : IsOpen s) :
    Metric.diam (openConvexHull s) = Metric.diam s := by sorry
