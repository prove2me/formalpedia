-- Prove2me | Theorems.hex_d1.hex_24.Thm_Auto_aux_mainAuxTwo_T_cast_eq
-- name    : Auto.aux_mainAuxTwo_T_cast_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:24.681961+00:00
-- url     : https://prove2.me/theorems/d124693c-39f7-5d10-b300-acfc2529d29f
-- title:
--   Auto: aux main Aux Two T cast eq
-- statement:
--   Complexification commutes with the logarithmic-derivative operator.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3784-L3809
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3784-L3809

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_mainAuxTwo_T_cast_eq (f : SchwartzMap ℝ ℝ) :
    (fun x : ℝ ↦
      ((Auto.aux_T
        (fun y : ℝ ↦ (f y : ℝ)) : ℝ → ℝ) x : ℂ)) =
      Auto.aux_T (fun x : ℝ ↦ (f x : ℂ)) := by sorry
