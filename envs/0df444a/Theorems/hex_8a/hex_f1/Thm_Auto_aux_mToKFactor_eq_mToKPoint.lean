-- Prove2me | Theorems.hex_8a.hex_f1.Thm_Auto_aux_mToKFactor_eq_mToKPoint
-- name    : Auto.aux_mToKFactor_eq_mToKPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:36:51.857252+00:00
-- url     : https://prove2.me/theorems/8af1bfd1-35c2-4c07-8f8a-f49131ec1f1e
-- title:
--   Auto: aux m To KFactor eq m To KPoint
-- statement:
--   The determinant-one factorization gives exactly the coordinate formula in the
--   definition of `K_k(M)`.  This identity transfers Haar preservation from the
--   elementary factor maps to the literal manuscript map.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L226-L260
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L226-L260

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

theorem Auto.aux_mToKFactor_eq_mToKPoint (d : ℕ)
    (q : (RealVector (d + 1) × ℝ) × RealVector d) :
    aux_mToKFactor d q =
      mToKPoint (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) q.1 q.2 := by sorry
