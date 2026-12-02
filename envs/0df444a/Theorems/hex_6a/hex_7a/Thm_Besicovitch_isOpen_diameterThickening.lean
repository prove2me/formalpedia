-- Prove2me | Theorems.hex_6a.hex_7a.Thm_Besicovitch_isOpen_diameterThickening
-- name    : Besicovitch.isOpen_diameterThickening
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:44.98943+00:00
-- url     : https://prove2.me/theorems/6a7a7333-2078-5dd5-a203-b6bdf87f8571
-- title:
--   Besicovitch: is Open diameter Thickening
-- statement:
--   Diameter thickenings are open.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L36-L38
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L36-L38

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

theorem Besicovitch.isOpen_diameterThickening (p : ℝ) (s : Set X) :
    IsOpen (diameterThickening p s) := by sorry
