-- Prove2me | Theorems.hex_73.hex_25.Thm_Auto_aux_mToK_tensorSquareExtension_one_eq
-- name    : Auto.aux_mToK_tensorSquareExtension_one_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:51:25.831487+00:00
-- url     : https://prove2.me/theorems/73252ec2-289c-5bb8-8157-c0f94fc8e287
-- title:
--   Auto: aux m To K tensor Square Extension one eq
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2117-L2132
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2117-L2132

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

theorem Auto.aux_mToK_tensorSquareExtension_one_eq
    (tildeM : MKernel 0) (phi : ℝ → ℝ)
    (u : RealVector 1 × ℝ) :
    mToK 1 (by omega) (tensorSquareExtension 1 (by omega) (0 : Fin 1) tildeM phi) u =
      tildeM default * phi (u.1 0 + u.2) * phi u.2 := by sorry
