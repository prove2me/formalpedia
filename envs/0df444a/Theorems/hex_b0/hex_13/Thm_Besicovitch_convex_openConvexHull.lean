-- Prove2me | Theorems.hex_b0.hex_13.Thm_Besicovitch_convex_openConvexHull
-- name    : Besicovitch.convex_openConvexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:28.34312+00:00
-- url     : https://prove2.me/theorems/b013b002-4224-5483-9663-8916bf9e0431
-- title:
--   Besicovitch: convex open Convex Hull
-- statement:
--   The open convex hull is convex.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L92-L94
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L92-L94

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

theorem Besicovitch.convex_openConvexHull (s : Set E) :
    Convex ℝ (openConvexHull s) := by sorry
