-- Prove2me | Theorems.hex_8d.hex_0b.Thm_Auto_aux_mToKPoint_at_nonlast
-- name    : Auto.aux_mToKPoint_at_nonlast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:45:06.941141+00:00
-- url     : https://prove2.me/theorems/8d0bedbb-5eca-5d15-b117-7891812270f4
-- title:
--   Auto: aux m To KPoint at nonlast
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1296-L1321
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1296-L1321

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

theorem Auto.aux_mToKPoint_at_nonlast (d : ℕ)
    (i : Fin (d + 2)) (hi : i ≠ Fin.last (d + 1))
    (z : RealVector (d + 2) × ℝ) (r : RealVector d) (q : ℝ) :
    ((mToKPoint (d + 2) (by omega) z
        ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).1 i,
      (mToKPoint (d + 2) (by omega) z
        ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).2 i) =
      (z.1 i + q, q) := by sorry
