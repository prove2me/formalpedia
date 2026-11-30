-- Prove2me | Theorems.hex_85.hex_2d.Thm_Auto_aux_integral_abs_gammaGaussian
-- name    : Auto.aux_integral_abs_gammaGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:33.175573+00:00
-- url     : https://prove2.me/theorems/852d5deb-7bd6-5c13-b54f-a9f434eb1c3f
-- title:
--   Auto: aux integral abs gamma Gaussian
-- statement:
--   The absolute integral of each gamma Gaussian is one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L791-L798
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L791-L798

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

theorem Auto.aux_integral_abs_gammaGaussian {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    (∫ v : RealPlane, |gammaGaussian γ i j v|) = 1 := by sorry
