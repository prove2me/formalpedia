-- Prove2me | Theorems.hex_7b.hex_5d.Thm_Besicovitch_isCompact_convexAttachment
-- name    : Besicovitch.isCompact_convexAttachment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:32.004382+00:00
-- url     : https://prove2.me/theorems/7b5dca54-5d3b-5292-96ad-b6bf080ae35c
-- title:
--   Besicovitch: is Compact convex Attachment
-- statement:
--   Attachments to a compact core are compact.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L43-L46
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L43-L46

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

theorem Besicovitch.isCompact_convexAttachment [CompleteSpace E] {F V : Set E} (hF : IsCompact F) :
    IsCompact (convexAttachment F V) := by sorry
