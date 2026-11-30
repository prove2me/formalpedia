-- Prove2me | Theorems.hex_60.hex_19.Thm_Auto_aux_leftBumpOne_leftBumpOne_weight_identity
-- name    : Auto.aux_leftBumpOne_leftBumpOne_weight_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:43.891355+00:00
-- url     : https://prove2.me/theorems/60191507-2ba7-5195-adfe-d78a56846b00
-- title:
--   Auto: aux left Bump One left Bump One weight identity
-- statement:
--   The Auto construction uses the aux left Bump One left Bump One weight identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10171-L10192
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10171-L10192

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

theorem Auto.aux_leftBumpOne_leftBumpOne_weight_identity (k : ℤ) :
    (ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) *
      (ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) =
        ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) := by sorry
