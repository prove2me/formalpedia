-- Prove2me | Theorems.hex_ba.hex_9c.Thm_Besicovitch_isClosed_convexAttachment
-- name    : Besicovitch.isClosed_convexAttachment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:45.688144+00:00
-- url     : https://prove2.me/theorems/ba9c3e31-8233-5a9d-8132-f4d5383a80bb
-- title:
--   Besicovitch: is Closed convex Attachment
-- statement:
--   A convex attachment is closed and convex.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L34-L36
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L34-L36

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

theorem Besicovitch.isClosed_convexAttachment (F V : Set E) :
    IsClosed (convexAttachment F V) := by sorry
