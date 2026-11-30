-- Prove2me | Theorems.hex_85.hex_4d.Thm_Auto_aux_eraseVector_eq
-- name    : Auto.aux_eraseVector_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:44:39.072897+00:00
-- url     : https://prove2.me/theorems/854da6e1-bce3-5376-be99-d6bd6df2e027
-- title:
--   Auto: aux erase Vector eq
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1286-L1290
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1286-L1290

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

theorem Auto.aux_eraseVector_eq (d : ℕ) (i : Fin (d + 2))
    (x : RealVector (d + 2)) :
    aux_eraseVector (d + 2) (by omega) i x = eraseVector i x := by sorry
