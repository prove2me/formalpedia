-- Prove2me | Theorems.hex_8f.hex_d6.Thm_Besicovitch_canonicalTriangleRadius_right_le_dist
-- name    : Besicovitch.canonicalTriangleRadius_right_le_dist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:19.23715+00:00
-- url     : https://prove2.me/theorems/8fd68862-58d7-5d99-a1dd-bfd3adabe25f
-- title:
--   Besicovitch: canonical Triangle Radius right le dist
-- statement:
--   The right radius is at most the root-to-right distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L82-L87
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L82-L87

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_right_le_dist (root left right : X) :
    canonicalTriangleRadius root left right .right ≤ dist root right := by sorry
