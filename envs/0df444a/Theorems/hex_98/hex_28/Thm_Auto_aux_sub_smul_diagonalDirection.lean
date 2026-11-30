-- Prove2me | Theorems.hex_98.hex_28.Thm_Auto_aux_sub_smul_diagonalDirection
-- name    : Auto.aux_sub_smul_diagonalDirection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:22:09.34284+00:00
-- url     : https://prove2.me/theorems/982880d4-be4b-51d5-b386-a5841106114f
-- title:
--   Auto: aux sub smul diagonal Direction
-- statement:
--   The affine formula relating `diagonalDirection` to `aux_diagonalShift`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L696-L713
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L696-L713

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

theorem Auto.aux_sub_smul_diagonalDirection (k : ℕ) (i : Fin k)
    (y : RealVector k × RealVector k) (q : ℝ) :
    y - q • diagonalDirection k i = aux_diagonalShift y i q := by sorry
