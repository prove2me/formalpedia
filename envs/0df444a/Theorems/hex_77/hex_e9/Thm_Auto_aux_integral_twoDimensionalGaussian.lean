-- Prove2me | Theorems.hex_77.hex_e9.Thm_Auto_aux_integral_twoDimensionalGaussian
-- name    : Auto.aux_integral_twoDimensionalGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:08:11.281506+00:00
-- url     : https://prove2.me/theorems/77e95f8f-75fc-5db2-a94c-cb32cb4a3ec0
-- title:
--   Auto: aux integral two Dimensional Gaussian
-- statement:
--   Every normalized two-dimensional Gaussian has integral one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L730-L747
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L730-L747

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

theorem Auto.aux_integral_twoDimensionalGaussian (q : Fin 2 → ℝ) (u : Fin 2)
    (hq : ∀ r, 0 < q r) :
    (∫ v : RealPlane, twoDimensionalGaussian q u v) = 1 := by sorry
