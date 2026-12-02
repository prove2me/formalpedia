-- Prove2me | Theorems.hex_52.hex_f6.Thm_Besicovitch_canonicalTriangleRadius_le_one
-- name    : Besicovitch.canonicalTriangleRadius_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:55.266058+00:00
-- url     : https://prove2.me/theorems/52f6effc-642a-597d-bca8-b050f1052034
-- title:
--   Besicovitch: canonical Triangle Radius le one
-- statement:
--   Unit root-to-child distances place every canonical radius in the unit interval.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L90-L96
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L90-L96

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_le_one (root left right : X)
    (hleft : dist root left ≤ 1) (hright : dist root right ≤ 1) (label : SixPointLabel) :
    canonicalTriangleRadius root left right label ≤ 1 := by sorry
