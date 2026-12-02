-- Prove2me | Theorems.hex_d2.hex_e4.Thm_Besicovitch_le_triangleMaximum
-- name    : Besicovitch.le_triangleMaximum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:04.667149+00:00
-- url     : https://prove2.me/theorems/d2e4d1e8-3223-5144-97dd-75ee360ce1f3
-- title:
--   Besicovitch: le triangle Maximum
-- statement:
--   Every labelled value is bounded by its triangle maximum.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L276-L278
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L276-L278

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

theorem Besicovitch.le_triangleMaximum (value : SixPointLabel → ℝ) (label : SixPointLabel) :
    value label ≤ triangleMaximum value := by sorry
