-- Prove2me | Theorems.hex_6e.hex_6d.Thm_Besicovitch_diam_diameterThickening_le
-- name    : Besicovitch.diam_diameterThickening_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:32.469984+00:00
-- url     : https://prove2.me/theorems/6e6d9970-2692-53fe-af8a-1f7db30dae23
-- title:
--   Besicovitch: diam diameter Thickening le
-- statement:
--   A nonnegative `p`-diameter thickening has diameter at most `(2p + 1)` times the original.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L41-L48
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L41-L48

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

theorem Besicovitch.diam_diameterThickening_le {p : ℝ} (hp : 0 ≤ p) (s : Set X) :
    Metric.diam (diameterThickening p s) ≤ (2 * p + 1) * Metric.diam s := by sorry
