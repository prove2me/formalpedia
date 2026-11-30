-- Prove2me | Theorems.hex_d1.hex_36.Thm_Auto_aux_window_square_fourier_algebra
-- name    : Auto.aux_window_square_fourier_algebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:55.891361+00:00
-- url     : https://prove2.me/theorems/d136c3cd-2d95-5ebb-9e40-636717c40bd3
-- title:
--   Auto: aux window square fourier algebra
-- statement:
--   The elementary square rearrangement used in `fourierTransformWindow`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2044-L2051
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2044-L2051

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_window_square_fourier_algebra (A B C : ℂ)
    (hAB : A * B = B) (hBC : C ^ 2 + (1 - B) ^ 2 = 1) :
    (A - B) ^ 2 = A ^ 2 - C ^ 2 := by sorry
