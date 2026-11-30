-- Prove2me | Theorems.hex_c4.hex_cd.Thm_Auto_aux_measurePreserving_mToKFactor
-- name    : Auto.aux_measurePreserving_mToKFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:52.474209+00:00
-- url     : https://prove2.me/theorems/c4cd8834-d5d0-5e17-b67b-ca870a983b8d
-- title:
--   Auto: aux measure Preserving m To KFactor
-- statement:
--   Haar preservation of the full determinant-one `M`-to-`K` coordinate factorization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L193-L198
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L193-L198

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

theorem Auto.aux_measurePreserving_mToKFactor (d : ℕ) :
    MeasurePreserving (aux_mToKFactor d) volume volume := by sorry
