-- Prove2me | Theorems.hex_92.hex_a9.Thm_Auto_aux_succAbove_nonlast_comm
-- name    : Auto.aux_succAbove_nonlast_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:43:46.944685+00:00
-- url     : https://prove2.me/theorems/92a92232-386d-50bb-8e4b-d165a750462e
-- title:
--   Auto: aux succ Above nonlast comm
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1209-L1217
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1209-L1217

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

theorem Auto.aux_succAbove_nonlast_comm (d : ℕ) (i : Fin (d + 2))
    (hi : i ≠ Fin.last (d + 1)) (a : Fin (d + 1)) (ha : a ≠ Fin.last d) :
    i.succAbove a =
      ((aux_nonlastIndex (d + 1) i hi).succAbove
        (aux_nonlastIndex d a ha)).castSucc := by sorry
