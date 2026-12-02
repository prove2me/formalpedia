-- Prove2me | Theorems.hex_99.hex_54.Thm_Besicovitch_SixPointPacking_ediam_ballUnionAt_le
-- name    : Besicovitch.SixPointPacking.ediam_ballUnionAt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:34.376312+00:00
-- url     : https://prove2.me/theorems/9954bd11-2709-5a93-a274-9f7682f2954d
-- title:
--   Six Point Packing: ediam ball Union At le
-- statement:
--   Exact scaling of center distances bounds the diameter of the physical ball union.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L51-L77
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L51-L77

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

theorem Besicovitch.SixPointPacking.ediam_ballUnionAt_le (packing : SixPointPacking normalized)
    (physical : SixPointConfiguration E) {scale : ℝ} (hscale : 0 ≤ scale)
    (hdistance : ∀ i j : packing.support,
      dist (physical i.1.1 i.1.2) (physical j.1.1 j.1.2) =
        scale * dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2)) :
    Metric.ediam (packing.ballUnionAt physical scale) ≤
      ENNReal.ofReal (scale * packing.virtualDiameter) := by sorry
