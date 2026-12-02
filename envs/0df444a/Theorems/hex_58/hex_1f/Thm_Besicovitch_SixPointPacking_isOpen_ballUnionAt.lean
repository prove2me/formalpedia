-- Prove2me | Theorems.hex_58.hex_1f.Thm_Besicovitch_SixPointPacking_isOpen_ballUnionAt
-- name    : Besicovitch.SixPointPacking.isOpen_ballUnionAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:35.423265+00:00
-- url     : https://prove2.me/theorems/581f9e8f-204d-5b0c-945c-7cfa4157da34
-- title:
--   Six Point Packing: is Open ball Union At
-- statement:
--   The physical ball union is open.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L45-L48
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L45-L48

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {normalized physical : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.isOpen_ballUnionAt (packing : SixPointPacking normalized)
    (physical : SixPointConfiguration E) (scale : ℝ) :
    IsOpen (packing.ballUnionAt physical scale) := by sorry
