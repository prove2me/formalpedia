-- Prove2me | Theorems.hex_68.hex_3e.Thm_Besicovitch_lowerOneDensity_isometry_image
-- name    : Besicovitch.lowerOneDensity_isometry_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:14:17.934178+00:00
-- url     : https://prove2.me/theorems/683eb815-cbc3-5bd0-b1ba-7609507817a6
-- title:
--   Besicovitch: lower One Density isometry image
-- statement:
--   Lower one-density is invariant under an isometry onto its image.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean#L30-L37
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean#L30-L37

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

theorem Besicovitch.lowerOneDensity_isometry_image {f : X → Y} (hf : Isometry f) (s : Set X) (x : X) :
    lowerOneDensity (f '' s) (f x) = lowerOneDensity s x := by sorry
