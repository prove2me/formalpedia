-- Prove2me | Theorems.hex_4d.hex_a0.Thm_Besicovitch_convexAttachment_isCompact_isConnected
-- name    : Besicovitch.convexAttachment_isCompact_isConnected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:15.870738+00:00
-- url     : https://prove2.me/theorems/4da05294-364a-44a7-9e54-48c6386cc50a
-- title:
--   Besicovitch: convex Attachment is Compact is Connected
-- statement:
--   A bad hole has a nonempty compact connected attachment.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L103-L113
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L103-L113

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

theorem Besicovitch.convexAttachment_isCompact_isConnected [CompleteSpace E] [Nontrivial E]
    [MeasurableSpace E] {mu : MeasureTheory.Measure E}
    {F V : Set E} {alpha : ℝ} (hF : IsCompact F)
    (halpha : 0 < alpha) (hV : V ∈ badConvexSets mu F alpha) :
    IsCompact (convexAttachment F V) ∧ IsConnected (convexAttachment F V) := by sorry
