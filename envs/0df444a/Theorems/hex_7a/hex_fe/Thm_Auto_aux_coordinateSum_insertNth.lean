-- Prove2me | Theorems.hex_7a.hex_fe.Thm_Auto_aux_coordinateSum_insertNth
-- name    : Auto.aux_coordinateSum_insertNth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:22:30.408227+00:00
-- url     : https://prove2.me/theorems/7afea1a2-3647-5b1e-a739-0b9cf3594d51
-- title:
--   Auto: aux coordinate Sum insert Nth
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1169-L1178
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1169-L1178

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

theorem Auto.aux_coordinateSum_insertNth (d : ℕ) (j : Fin (d + 1))
    (r : RealVector d) (q : ℝ) :
    coordinateSum (j.insertNth q r) = q + coordinateSum r := by sorry
