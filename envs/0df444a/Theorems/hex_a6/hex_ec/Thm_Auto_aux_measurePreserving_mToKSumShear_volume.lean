-- Prove2me | Theorems.hex_a6.hex_ec.Thm_Auto_aux_measurePreserving_mToKSumShear_volume
-- name    : Auto.aux_measurePreserving_mToKSumShear_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:52.582922+00:00
-- url     : https://prove2.me/theorems/a6ec957f-0855-5727-9e7c-26acb40cb0c7
-- title:
--   Auto: aux measure Preserving m To KSum Shear volume
-- statement:
--   The volume-form version of the coordinate-sum shear, for composing affine changes.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L118-L125
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L118-L125

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_mToKSumShear_volume (k : ℕ) :
    MeasurePreserving (aux_mToKSumShear k) volume volume := by sorry
