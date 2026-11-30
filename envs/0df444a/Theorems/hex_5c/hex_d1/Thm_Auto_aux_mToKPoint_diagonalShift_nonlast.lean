-- Prove2me | Theorems.hex_5c.hex_d1.Thm_Auto_aux_mToKPoint_diagonalShift_nonlast
-- name    : Auto.aux_mToKPoint_diagonalShift_nonlast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:55:34.290782+00:00
-- url     : https://prove2.me/theorems/5cd1da9b-0fea-5994-b2a9-a72110fdd1ef
-- title:
--   Auto: aux m To KPoint diagonal Shift nonlast
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It transports a diagonal shift in a nonfinal
--   coordinate through `mToKPoint`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2271-L2304
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2271-L2304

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

theorem Auto.aux_mToKPoint_diagonalShift_nonlast (d : ℕ) (j : Fin d)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) (q : ℝ) :
    aux_diagonalShift
      (mToKPoint (d + 1) (by omega) z (aux_fibreTranslate d j q p))
      j.castSucc q =
    mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p := by sorry
