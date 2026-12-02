-- Prove2me | Theorems.hex_d7.hex_a1.Thm_Besicovitch_canonicalTriangleRadius_sum
-- name    : Besicovitch.canonicalTriangleRadius_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:04.984951+00:00
-- url     : https://prove2.me/theorems/d7a15c67-1580-5db0-acae-07e7801864f5
-- title:
--   Besicovitch: canonical Triangle Radius sum
-- statement:
--   The canonical triangle's total radius is its semiperimeter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L26-L33
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L26-L33

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.canonicalTriangleRadius_sum {X : Type*} [PseudoMetricSpace X]
    (root left right : X) :
    canonicalTriangleRadius root left right .root +
      canonicalTriangleRadius root left right .left +
      canonicalTriangleRadius root left right .right =
      (dist root left + dist root right + dist left right) / 2 := by sorry
