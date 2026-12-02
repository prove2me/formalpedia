-- Prove2me | Theorems.hex_50.hex_17.Thm_Besicovitch_SixPointPacking_sum_radiusAt
-- name    : Besicovitch.SixPointPacking.sum_radiusAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:29.498375+00:00
-- url     : https://prove2.me/theorems/5017b1a7-4621-52d2-a5ef-9ecf03f2e19f
-- title:
--   Six Point Packing: sum radius At
-- statement:
--   The physical radii sum is the scale times the normalized radii sum.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L39-L42
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L39-L42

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

theorem Besicovitch.SixPointPacking.sum_radiusAt (packing : SixPointPacking normalized) (scale : ℝ) :
    (∑ i ∈ packing.support.attach, scale * (packing.radius i : ℝ)) =
      scale * packing.totalRadius := by sorry
