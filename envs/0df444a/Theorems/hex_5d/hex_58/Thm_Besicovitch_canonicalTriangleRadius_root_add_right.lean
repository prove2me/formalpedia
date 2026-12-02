-- Prove2me | Theorems.hex_5d.hex_58.Thm_Besicovitch_canonicalTriangleRadius_root_add_right
-- name    : Besicovitch.canonicalTriangleRadius_root_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:51.812761+00:00
-- url     : https://prove2.me/theorems/5d583572-0dc8-5c08-8f75-67e46538c4ef
-- title:
--   Besicovitch: canonical Triangle Radius root add right
-- statement:
--   The root and right canonical radii sum to their center distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L38-L42
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L38-L42

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_root_add_right (root left right : X) :
    canonicalTriangleRadius root left right .root +
      canonicalTriangleRadius root left right .right = dist root right := by sorry
