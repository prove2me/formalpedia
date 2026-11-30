-- Prove2me | Theorems.hex_96.hex_50.Thm_Auto_aux_measurePreserving_mToKReassociate
-- name    : Auto.aux_measurePreserving_mToKReassociate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:41.906286+00:00
-- url     : https://prove2.me/theorems/96503ef4-5e03-5386-a04d-b78fad8bbd8f
-- title:
--   Auto: aux measure Preserving m To KReassociate
-- statement:
--   Haar preservation of `aux_mToKReassociate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L75-L88
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L75-L88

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

theorem Auto.aux_measurePreserving_mToKReassociate (k : ℕ) :
    MeasurePreserving (aux_mToKReassociate k)
    (((volume : Measure (RealVector k)).prod (volume : Measure ℝ)).prod
      (volume : Measure (RealVector (k - 1))))
    ((volume : Measure (RealVector k)).prod
      ((volume : Measure (RealVector (k - 1))).prod (volume : Measure ℝ))) := by sorry
