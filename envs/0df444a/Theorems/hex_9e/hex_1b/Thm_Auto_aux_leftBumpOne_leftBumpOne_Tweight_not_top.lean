-- Prove2me | Theorems.hex_9e.hex_1b.Thm_Auto_aux_leftBumpOne_leftBumpOne_Tweight_not_top
-- name    : Auto.aux_leftBumpOne_leftBumpOne_Tweight_not_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:01.468399+00:00
-- url     : https://prove2.me/theorems/9e1ba7b9-3b81-5a33-8db1-2995dcdae4ed
-- title:
--   Auto: aux left Bump One left Bump One Tweight not top
-- statement:
--   The Auto construction uses the aux left Bump One left Bump One Tweight not top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10208-L10210
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10208-L10210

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

theorem Auto.aux_leftBumpOne_leftBumpOne_Tweight_not_top (k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) ≠ ∞ := by sorry
