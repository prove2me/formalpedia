-- Prove2me | Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter
-- name    : Besicovitch.SixPointPacking.pair_le_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:50:53.42484+00:00
-- url     : https://prove2.me/theorems/94a91bc4-814e-551d-ad31-ececcea3e19c
-- title:
--   Six Point Packing: pair le virtual Diameter
-- statement:
--   Every supported pair contributes at most the virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L62-L73
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean#L62-L73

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

theorem Besicovitch.SixPointPacking.pair_le_virtualDiameter (i j : packing.support) :
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j ≤ packing.virtualDiameter := by sorry
