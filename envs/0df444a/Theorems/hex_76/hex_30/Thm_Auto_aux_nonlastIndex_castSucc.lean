-- Prove2me | Theorems.hex_76.hex_30.Thm_Auto_aux_nonlastIndex_castSucc
-- name    : Auto.aux_nonlastIndex_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:59.585152+00:00
-- url     : https://prove2.me/theorems/7630e737-4d79-5500-b7a5-e2ccb7ecefb7
-- title:
--   Auto: aux nonlast Index cast Succ
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1146-L1149
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1146-L1149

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

theorem Auto.aux_nonlastIndex_castSucc (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    (aux_nonlastIndex n i hi).castSucc = i := by sorry
