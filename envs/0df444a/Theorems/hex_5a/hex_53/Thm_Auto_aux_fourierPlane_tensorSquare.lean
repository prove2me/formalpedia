-- Prove2me | Theorems.hex_5a.hex_53.Thm_Auto_aux_fourierPlane_tensorSquare
-- name    : Auto.aux_fourierPlane_tensorSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:45.518132+00:00
-- url     : https://prove2.me/theorems/5a539c5a-9c5a-466f-b496-ff438d033dae
-- title:
--   Auto: aux fourier Plane tensor Square
-- statement:
--   The Auto construction uses the aux fourier Plane tensor Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2992-L2996
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2992-L2996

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

theorem Auto.aux_fourierPlane_tensorSquare (f : ℝ → ℝ) (xi eta : ℝ) :
    aux_fourierPlane (tensorSquare f) (xi, eta) =
      aux_fourierReal f xi * aux_fourierReal f eta := by sorry
