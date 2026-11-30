-- Prove2me | Theorems.hex_b5.hex_7a.Thm_Auto_aux_measurePreserving_mToKSumShear
-- name    : Auto.aux_measurePreserving_mToKSumShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:46.690127+00:00
-- url     : https://prove2.me/theorems/b57a48f0-aeec-55fa-8e42-b9497d21d932
-- title:
--   Auto: aux measure Preserving m To KSum Shear
-- statement:
--   Haar preservation of `aux_mToKSumShear`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L97-L105
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L97-L105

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

theorem Auto.aux_measurePreserving_mToKSumShear (k : ℕ) :
    MeasurePreserving (aux_mToKSumShear k)
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ)))
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ))) := by sorry
