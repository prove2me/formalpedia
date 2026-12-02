-- Prove2me | Theorems.hex_8c.hex_b3.Thm_Besicovitch_canonicalTriangleRadius_root_add_left
-- name    : Besicovitch.canonicalTriangleRadius_root_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:55.26029+00:00
-- url     : https://prove2.me/theorems/8cb376c3-750a-5006-a25d-2d04fec421c1
-- title:
--   Besicovitch: canonical Triangle Radius root add left
-- statement:
--   The root and left canonical radii sum to their center distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L31-L35
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L31-L35

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_root_add_left (root left right : X) :
    canonicalTriangleRadius root left right .root +
      canonicalTriangleRadius root left right .left = dist root left := by sorry
