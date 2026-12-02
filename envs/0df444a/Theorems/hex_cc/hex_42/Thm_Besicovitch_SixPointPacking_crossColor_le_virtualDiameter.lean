-- Prove2me | Theorems.hex_cc.hex_42.Thm_Besicovitch_SixPointPacking_crossColor_le_virtualDiameter
-- name    : Besicovitch.SixPointPacking.crossColor_le_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:50:52.300742+00:00
-- url     : https://prove2.me/theorems/cc42e61f-e159-5890-902a-8ccb54c33c32
-- title:
--   Six Point Packing: cross Color le virtual Diameter
-- statement:
--   A lower bound between the two colors is inherited by the virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L92-L101
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L92-L101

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

theorem Besicovitch.SixPointPacking.crossColor_le_virtualDiameter {lower : ℝ}
    (hcross : ∀ redLabel blueLabel,
      (.red, redLabel) ∈ packing.support → (.blue, blueLabel) ∈ packing.support →
        lower ≤ dist (configuration .red redLabel) (configuration .blue blueLabel)) :
    lower ≤ packing.virtualDiameter := by sorry
