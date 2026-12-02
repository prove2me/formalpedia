-- Prove2me | Theorems.hex_5a.hex_4e.Thm_Besicovitch_SixPointPacking_dist_le_virtualDiameter
-- name    : Besicovitch.SixPointPacking.dist_le_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:50:53.47952+00:00
-- url     : https://prove2.me/theorems/5a4e6456-1d59-5432-9b2a-4b9be8d83136
-- title:
--   Six Point Packing: dist le virtual Diameter
-- statement:
--   Every supported center distance is at most the virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L83-L89
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L83-L89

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

theorem Besicovitch.SixPointPacking.dist_le_virtualDiameter (i j : packing.support) :
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
      packing.virtualDiameter := by sorry
