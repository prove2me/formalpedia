-- Prove2me | Theorems.hex_72.hex_e0.Thm_Auto_aux_mToKDiagonalRawEquiv_apply
-- name    : Auto.aux_mToKDiagonalRawEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:56:11.484238+00:00
-- url     : https://prove2.me/theorems/72e0738c-1dfc-5d7f-b6a6-7e2b60c5a98d
-- title:
--   Auto: aux m To KDiagonal Raw Equiv apply
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It gives the coordinate formula for
--   `aux_mToKDiagonalRawEquiv`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2378-L2384
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2378-L2384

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

theorem Auto.aux_mToKDiagonalRawEquiv_apply (k : ℕ) (hk : 1 ≤ k) (i : Fin k)
    (z : RealVector k × ℝ) (p : RealVector (k - 1)) (q : ℝ) :
    aux_mToKDiagonalRawEquiv k hk i (z, (p, q)) =
      (aux_diagonalShift (mToKPoint k hk z p) i q, q) := by sorry
