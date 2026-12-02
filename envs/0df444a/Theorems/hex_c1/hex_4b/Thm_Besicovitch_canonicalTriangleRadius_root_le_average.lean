-- Prove2me | Theorems.hex_c1.hex_4b.Thm_Besicovitch_canonicalTriangleRadius_root_le_average
-- name    : Besicovitch.canonicalTriangleRadius_root_le_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:16.247125+00:00
-- url     : https://prove2.me/theorems/c14b6559-2c6a-5680-9312-5306355c898d
-- title:
--   Besicovitch: canonical Triangle Radius root le average
-- statement:
--   The root radius is at most the average root-to-child distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L67-L71
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L67-L71

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_root_le_average (root left right : X) :
    canonicalTriangleRadius root left right .root ≤
      (dist root left + dist root right) / 2 := by sorry
