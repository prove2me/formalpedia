-- Prove2me | Theorems.hex_ad.hex_ea.Thm_Auto_aux_leftBumpOne_ofReal_sqrt_rpow_product
-- name    : Auto.aux_leftBumpOne_ofReal_sqrt_rpow_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:27.626882+00:00
-- url     : https://prove2.me/theorems/adea5f77-4e96-50bc-a05a-b0110fac3501
-- title:
--   Auto: aux left Bump One of Real sqrt rpow product
-- statement:
--   The Auto construction uses the aux left Bump One of Real sqrt rpow product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10362-L10390
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10362-L10390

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

theorem Auto.aux_leftBumpOne_ofReal_sqrt_rpow_product (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) *
        ENNReal.ofReal C ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal D ^ ((2 : ℝ)⁻¹) =
      ENNReal.ofReal
        (Real.sqrt C * Real.sqrt D * Real.rpow 2 ((k : ℝ) / 2)) := by sorry
