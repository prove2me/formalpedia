-- Prove2me | Theorems.hex_78.hex_c9.Thm_Auto_aux_measurePreserving_singlyCancellativeLiftScalarShear
-- name    : Auto.aux_measurePreserving_singlyCancellativeLiftScalarShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:09:25.582582+00:00
-- url     : https://prove2.me/theorems/78c9d0d2-e803-4082-b649-5c690baeda15
-- title:
--   Auto: aux measure Preserving singly Cancellative Lift Scalar Shear
-- statement:
--   Haar preservation of the scalar part of the lifted-kernel shear.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4953-L5025
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4953-L5025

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

theorem Auto.aux_measurePreserving_singlyCancellativeLiftScalarShear (k : ℕ) :
    MeasurePreserving (aux_singlyCancellativeLiftScalarShear k) volume volume := by sorry
