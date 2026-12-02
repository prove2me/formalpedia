-- Prove2me | Theorems.hex_9d.hex_22.Thm_Besicovitch_sdiff_iUnion_touchingBadConvexSets_subset_core
-- name    : Besicovitch.sdiff_iUnion_touchingBadConvexSets_subset_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:00.072201+00:00
-- url     : https://prove2.me/theorems/9d220037-824e-52e6-9aed-7492547a1b74
-- title:
--   Besicovitch: sdiff i Union touching Bad Convex Sets subset core
-- statement:
--   Removing every three-diameter enlargement which touches `C` leaves only points of the compact
--   core `F`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/AttachmentLocalization.lean#L31-L49
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/AttachmentLocalization.lean#L31-L49

module
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
public import Definitions.hex_2e.hex_c8.Def_Besicovitch_Rectifiability_ComponentDiameter
public import Definitions.hex_96.hex_91.Def_Besicovitch_Rectifiability_AttachmentLocalization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E]

theorem Besicovitch.sdiff_iUnion_touchingBadConvexSets_subset_core
    {mu : MeasureTheory.Measure E}
    {F C : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hC : C ⊆ compactAttachmentUnion F chosen) :
    C \ ⋃ V : touchingBadConvexSets 3 chosen C,
        diameterThickening 3 (V : Set E) ⊆ F := by sorry
