-- Prove2me | Theorems.hex_a0.hex_cb.Thm_Besicovitch_canonicalTriangleRadius_left_le_dist
-- name    : Besicovitch.canonicalTriangleRadius_left_le_dist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:16.338039+00:00
-- url     : https://prove2.me/theorems/a0cb0ce6-5cf7-5638-87c3-aa4628862239
-- title:
--   Besicovitch: canonical Triangle Radius left le dist
-- statement:
--   The left radius is at most the root-to-left distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L74-L79
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L74-L79

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_left_le_dist (root left right : X) :
    canonicalTriangleRadius root left right .left ≤ dist root left := by sorry
