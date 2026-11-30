-- Prove2me | Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
-- name    : Auto.aux_memW0_tensorSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:56:46.246125+00:00
-- url     : https://prove2.me/theorems/77d2cc9f-bb3e-56b4-a887-51717f2b9156
-- title:
--   Auto: aux mem W0 tensor Square
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L604-L607
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L604-L607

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

theorem Auto.aux_memW0_tensorSquare (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (tensorSquare phi) := by sorry
