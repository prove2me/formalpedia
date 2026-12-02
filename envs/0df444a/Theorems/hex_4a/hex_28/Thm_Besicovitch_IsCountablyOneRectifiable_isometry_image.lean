-- Prove2me | Theorems.hex_4a.hex_28.Thm_Besicovitch_IsCountablyOneRectifiable_isometry_image
-- name    : Besicovitch.IsCountablyOneRectifiable.isometry_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:14:17.92441+00:00
-- url     : https://prove2.me/theorems/4a28d70e-de9a-5b2b-9269-b72951aead8b
-- title:
--   Is Countably One Rectifiable: isometry image
-- statement:
--   Isometric images of countably one-rectifiable sets are countably one-rectifiable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean#L40-L54
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean#L40-L54

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_39.hex_60.Def_Besicovitch_Rectifiability_Isometry
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem Besicovitch.IsCountablyOneRectifiable.isometry_image {s : Set X}
    (hs : IsCountablyOneRectifiable s) {f : X → Y} (hf : Isometry f) :
    IsCountablyOneRectifiable (f '' s) := by sorry
