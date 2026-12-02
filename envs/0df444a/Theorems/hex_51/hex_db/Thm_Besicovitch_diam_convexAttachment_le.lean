-- Prove2me | Theorems.hex_51.hex_db.Thm_Besicovitch_diam_convexAttachment_le
-- name    : Besicovitch.diam_convexAttachment_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:55.680052+00:00
-- url     : https://prove2.me/theorems/51db9cfe-c84a-5efe-aec5-695120208c95
-- title:
--   Besicovitch: diam convex Attachment le
-- statement:
--   An attachment has diameter at most five times the diameter of its hole.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L58-L69
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L58-L69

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

theorem Besicovitch.diam_convexAttachment_le {F V : Set E} (hV : IsBounded V) :
    Metric.diam (convexAttachment F V) ≤ 5 * Metric.diam V := by sorry
