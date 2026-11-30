-- Prove2me | Theorems.hex_c1.hex_03.Thm_Auto_fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- name    : Auto.fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:36.79269+00:00
-- url     : https://prove2.me/theorems/c1030d5d-2681-5f93-a8ec-266592255c1b
-- title:
--   Auto: four Scale rpow neg one mul sqrt sq cancel
-- statement:
--   The Auto construction uses the four Scale rpow neg one mul sqrt sq cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L228-L252
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L228-L252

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

theorem Auto.fourScale_rpow_neg_one_mul_sqrt_sq_cancel (c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = c := by sorry
