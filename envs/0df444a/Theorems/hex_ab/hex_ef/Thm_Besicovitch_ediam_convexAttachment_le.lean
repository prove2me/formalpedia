-- Prove2me | Theorems.hex_ab.hex_ef.Thm_Besicovitch_ediam_convexAttachment_le
-- name    : Besicovitch.ediam_convexAttachment_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:38.79316+00:00
-- url     : https://prove2.me/theorems/abef7dbc-3692-5a01-b2a5-9f3c2fb7f4e6
-- title:
--   Besicovitch: ediam convex Attachment le
-- statement:
--   The same five-fold bound holds for extended diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L72-L82
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L72-L82

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.ediam_convexAttachment_le {F V : Set E} (hV : IsBounded V) :
    Metric.ediam (convexAttachment F V) ≤ ENNReal.ofReal 5 * Metric.ediam V := by sorry
