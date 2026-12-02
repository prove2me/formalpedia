-- Prove2me | Theorems.hex_4e.hex_23.Thm_Besicovitch_SixPointPacking_two_mul_radius_le_virtualDiameter
-- name    : Besicovitch.SixPointPacking.two_mul_radius_le_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:50:52.429233+00:00
-- url     : https://prove2.me/theorems/4e236b0f-44f4-5c4f-97b5-6341ff43ce60
-- title:
--   Six Point Packing: two mul radius le virtual Diameter
-- statement:
--   Twice any supported radius is at most the virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L104-L106
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L104-L106

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)

theorem Besicovitch.SixPointPacking.two_mul_radius_le_virtualDiameter (i : packing.support) :
    2 * (packing.radius i : ℝ) ≤ packing.virtualDiameter := by sorry
