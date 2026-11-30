-- Prove2me | Theorems.hex_76.hex_45.Thm_Auto_aux_measurePreserving_cubeDifference_symm
-- name    : Auto.aux_measurePreserving_cubeDifference_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:24:06.024182+00:00
-- url     : https://prove2.me/theorems/76454ff3-2b24-593b-8408-7d546787fdb8
-- title:
--   Auto: aux measure Preserving cube Difference symm
-- statement:
--   The inverse determinant-one cube change of variables
--   $(y^0,u) \mapsto (y^0,y^0+u)$, used to restore the original cube coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L456-L463
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L456-L463

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_cubeDifference_symm (d : ℕ) :
    MeasurePreserving
      (fun y : RealVector d × RealVector d => (y.1, y.1 + y.2))
      ((volume : Measure (RealVector d)).prod (volume : Measure (RealVector d)))
      ((volume : Measure (RealVector d)).prod (volume : Measure (RealVector d))) := by sorry
