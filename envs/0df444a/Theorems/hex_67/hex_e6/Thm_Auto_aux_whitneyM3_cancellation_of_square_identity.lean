-- Prove2me | Theorems.hex_67.hex_e6.Thm_Auto_aux_whitneyM3_cancellation_of_square_identity
-- name    : Auto.aux_whitneyM3_cancellation_of_square_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:47.095917+00:00
-- url     : https://prove2.me/theorems/67e6f13b-4b7b-409c-84ee-e9fb0332c2a5
-- title:
--   Auto: aux whitney M3 cancellation of square identity
-- statement:
--   The Auto construction uses the aux whitney M3 cancellation of square identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4276-L4290
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4276-L4290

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

theorem Auto.aux_whitneyM3_cancellation_of_square_identity
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (hK : MemW0 K) (hp : MemW0 p) (hf : MemW0 f)
    (xi : ℝ)
    (hpeven : aux_fourierReal p (-xi) = aux_fourierReal p xi)
    (hfeven : aux_fourierReal f (-xi) = aux_fourierReal f xi)
    (hsquare : aux_fourierReal p xi ^ 2 =
      2 * aux_fourierReal f xi ^ 2 - aux_fourierPlane K (xi, -xi)) :
    aux_fourierPlane
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) (xi, -xi) = 0 := by sorry
