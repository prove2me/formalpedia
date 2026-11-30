-- Prove2me | Theorems.hex_59.hex_a6.Thm_Auto_aux_integral_gaussianRescale
-- name    : Auto.aux_integral_gaussianRescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:06:37.157614+00:00
-- url     : https://prove2.me/theorems/59a6ca60-7a3c-553e-9f16-d3dd3c5a1ee1
-- title:
--   Auto: aux integral gaussian Rescale
-- statement:
--   The normalized one-dimensional rescaled Gaussian has integral one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L638-L644
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L638-L644

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_integral_gaussianRescale (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, gaussianRescale t x) = 1 := by sorry
